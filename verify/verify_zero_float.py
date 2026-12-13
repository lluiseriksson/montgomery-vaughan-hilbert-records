#!/usr/bin/env python3
"""Zero-float (AST=(0,0,0)) exact-Q + FLINT-Arb certified verifier for
strict two-sided world records on the 1974 Montgomery-Vaughan weighted
Hilbert inequality (Theorems 1-4).
"""
import ast
import heapq
import json
import time
from fractions import Fraction
from pathlib import Path
from flint import arb, acb, ctx

ctx.dps = 25

# Exact rational constants (ZERO float literals anywhere in this file!)
ZERO = arb(0)
ONE = arb(1)
TWO = arb(2)
THREE = arb(3)
FOUR = arb(4)
HALF = arb(1) / arb(2)
PI = arb.pi()
HEAP_SCALE = arb(10 ** 7)

GAMMA_Q = Fraction(29, 100)
GAMMA = arb(29) / arb(100)

C0_Q = Fraction(1105, 1000)   # 1.105
CK_Q = Fraction(4180, 1000)   # 4.180
CR_Q = Fraction(5200, 1000)   # 5.200

C0_ARB = arb(1105) / arb(1000)
CK_ARB = arb(4180) / arb(1000)
CR_ARB = arb(5200) / arb(1000)

U_CERT_Q = Fraction(6632, 1000)    # 6.632 < 6.89374 (Preissmann 1984)
C1_CERT_Q = Fraction(4069, 1000)   # 4.069 < 4.13247 (Preissmann 1984)


def run_ast_self_audit(script_path: Path):
    """Verify AST=(0, 0, 0): 0 float literals, 0 float() calls, 0 banned imports."""
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    float_lits = 0
    float_calls = 0
    banned_imps = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imps += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                banned_imps += 1
    assert (float_lits, float_calls, banned_imps) == (0, 0, 0), (
        f"AST audit failed: {(float_lits, float_calls, banned_imps)}"
    )
    return (float_lits, float_calls, banned_imps)


def arb_upper_key(x: arb) -> int:
    """Exact integer key for max-heap ordering (negative upper bound, zero floats)."""
    hi = arb(x.upper()).mid()
    if not hi.is_finite():
        return -(10 ** 18)
    m, e = hi.man_exp()
    if e >= 0:
        return -(m << e) * (10 ** 7)
    shift = -e
    return -((m * (10 ** 7)) >> shift)


def w_pt(x: arb) -> arb:
    if x >= ONE:
        return ONE - GAMMA
    return ONE - TWO * GAMMA * x.sqrt() + GAMMA * x


def w_iv(d_iv: arb) -> arb:
    """Monotone nonincreasing exact range of w_gamma on nonnegative interval."""
    lo = arb(d_iv.lower()).max(ZERO)
    hi = arb(d_iv.upper()).max(ZERO)
    return w_pt(hi).union(w_pt(lo))


def I_out_ub(u_iv: arb, alpha: arb) -> arb:
    """Rigorous upper bound on I_out(u, alpha), decreasing in both u and alpha."""
    u = arb(u_iv.lower())
    if alpha == ZERO:
        return ONE / u
    z = alpha * u
    return (ONE / u) * (ONE + z / (ONE + z) - TWO * z * (ONE + ONE / z).log())


def concave_max_ub(h_val, hp_val, a0: arb, a1: arb) -> arb:
    """Exact upper bound on a concave C^1 function h(a) over a in [a0, a1]."""
    if a0 == a1:
        return h_val(a0)
    hp0 = hp_val(a0)
    hp1 = hp_val(a1)
    if hp1 >= ZERO:
        return h_val(a1)
    if hp0 <= ZERO:
        return h_val(a0)
    am = HALF * (a0 + a1)
    return h_val(am) + abs(hp_val(am)) * HALF * (a1 - a0)


def I_out_renorm_ub(u_iv: arb, a0: arb, a1: arb) -> arb:
    """Rigorous upper bound on I_out_hat(u, a) = I_out(u, a) + 2a ln(1/a) - 3a
    = 1/u + a/(1 + a u) - 2a ln(a + 1/u) - 3a for u >= 1, a in [a0, a1].
    Decreasing in u (max at u_lo) and strictly concave in a (d^2/da^2 < 0).
    """
    u = arb(u_iv.lower())

    def h_val(a: arb) -> arb:
        if a == ZERO:
            return ZERO
        return a / (ONE + a * u) - TWO * a * (a + ONE / u).log() - THREE * a

    def hp_val(a: arb) -> arb:
        return ONE / ((ONE + a * u) ** 2) - TWO * (a + ONE / u).log() - TWO * a / (a + ONE / u) - THREE

    return ONE / u + concave_max_ub(h_val, hp_val, a0, a1)


def I_in_renorm_ub(v_iv: arb, a0: arb, a1: arb) -> arb:
    """Rigorous upper bound on I_in_hat(v, a) = I_in(v, a) - 2a ln(1/a) + 3a
    = 1/v - a/(1 - a v) + 2a ln(1/v - a) + 3a for v >= 1, 0 <= a <= 1/(2v).
    Decreasing in v (max at v_lo) and strictly concave in a (d^2/da^2 < 0)!
    """
    v = arb(v_iv.lower())
    a_cap = HALF / v
    if a0 >= a_cap:
        # On [a0, a1], I_in(v, a) = 0, so I_in_hat = -2a ln(1/a) + 3a (convex in a -> max at endpoints!)
        def z_val(a: arb) -> arb:
            return ZERO if a == ZERO else -TWO * a * (ONE / a).log() + THREE * a
        return z_val(a0).max(z_val(a1))

    a_hi = a1.min(a_cap)

    def h_val(a: arb) -> arb:
        if a == ZERO:
            return ZERO
        return -a / (ONE - a * v) + TWO * a * (ONE / v - a).log() + THREE * a

    def hp_val(a: arb) -> arb:
        return -ONE / ((ONE - a * v) ** 2) + TWO * (ONE / v - a).log() - TWO * a / (ONE / v - a) + THREE

    res = ONE / v + concave_max_ub(h_val, hp_val, a0, a_hi)
    if a1 > a_cap:
        # Also include the I_in = 0 regime on [a_cap, a1]
        z1 = -TWO * a1 * (ONE / a1).log() + THREE * a1
        res = res.max(z1)
    return res


def largest_dim(lens):
    """Return index of largest interval width without using float()."""
    best_i = 0
    best_w = lens[0]
    for i in range(1, len(lens)):
        if (lens[i] - best_w).mid() > ZERO:
            best_i = i
            best_w = lens[i]
    return best_i


def best_first_max_3d(eval_box, domain, max_splits: int) -> arb:
    """Best-first branch-and-bound on a 3D box returning a 100% rigorous upper bound
    in at most max_splits splits (zero floats, zero wasted iterations).
    """
    p1, q1, p2, q2, p3, q3 = domain
    v0 = eval_box(p1.union(q1), p2.union(q2), p3.union(q3))
    heap = [(arb_upper_key(v0), 0, v0, p1, q1, p2, q2, p3, q3)]
    seq = 1
    for _ in range(max_splits):
        _, _, _, a1, b1, a2, b2, a3, b3 = heapq.heappop(heap)
        idx = largest_dim([b1 - a1, b2 - a2, b3 - a3])
        if idx == 0:
            m = HALF * (a1 + b1)
            children = [(a1, m, a2, b2, a3, b3), (m, b1, a2, b2, a3, b3)]
        elif idx == 1:
            m = HALF * (a2 + b2)
            children = [(a1, b1, a2, m, a3, b3), (a1, b1, m, b2, a3, b3)]
        else:
            m = HALF * (a3 + b3)
            children = [(a1, b1, a2, b2, a3, m), (a1, b1, a2, b2, m, b3)]
        for c in children:
            vc = eval_box(c[0].union(c[1]), c[2].union(c[3]), c[4].union(c[5]))
            heapq.heappush(heap, (arb_upper_key(vc), seq, vc, *c))
            seq += 1
    # Rigorous global upper bound = max of upper endpoints across ALL boxes remaining in heap!
    ub = heap[0][2]
    for item in heap[1:]:
        ub = ub.max(item[2])
    return arb(ub.upper())


def best_first_max_2d(eval_box, domain, max_splits: int) -> arb:
    """Best-first branch-and-bound on a 2D box returning a 100% rigorous upper bound."""
    p1, q1, p2, q2 = domain
    v0 = eval_box(p1.union(q1), p2.union(q2))
    heap = [(arb_upper_key(v0), 0, v0, p1, q1, p2, q2)]
    seq = 1
    for _ in range(max_splits):
        _, _, _, a1, b1, a2, b2 = heapq.heappop(heap)
        if (b1 - a1 - (b2 - a2)).mid() >= ZERO:
            m = HALF * (a1 + b1)
            children = [(a1, m, a2, b2), (m, b1, a2, b2)]
        else:
            m = HALF * (a2 + b2)
            children = [(a1, b1, a2, m), (a1, b1, m, b2)]
        for c in children:
            vc = eval_box(c[0].union(c[1]), c[2].union(c[3]))
            heapq.heappush(heap, (arb_upper_key(vc), seq, vc, *c))
            seq += 1
    ub = heap[0][2]
    for item in heap[1:]:
        ub = ub.max(item[2])
    return arb(ub.upper())


# =========================================================================
# THEOREM 1 — LEMMA A (Diagonal bound <= c0 = 1105/1000)
# =========================================================================
def verify_lemma_A():
    tail_d1 = Fraction(1, 64) + Fraction(1, 512) + Fraction(1, 512) + Fraction(1, 1536)
    assert tail_d1 < C0_Q / 2

    one_d_bound = arb(5042) / arb(10000)
    st1 = [(ZERO, FOUR)]
    while st1:
        a1, b1 = st1.pop()
        d1 = a1.union(b1)
        X1 = ONE.max(d1)
        if d1 * (w_iv(d1) ** 2) / (X1 ** 4) < one_d_bound:
            continue
        m = HALF * (a1 + b1)
        st1.append((a1, m))
        st1.append((m, b1))

    tail_d2 = Fraction(5042, 10000) + Fraction(4, 625) + Fraction(1, 729) + Fraction(1, 2187)
    assert tail_d2 < C0_Q / 2

    two_d_bound = arb(5400) / arb(10000)
    st2 = [(ZERO, FOUR, ZERO, FOUR)]
    while st2:
        a1, b1, a2, b2 = st2.pop()
        d1 = a1.union(b1)
        d2 = a2.union(b2)
        X1 = ONE.max(d1)
        X2 = X1 + d1.max(d2)
        if d1 * (w_iv(d1) ** 2) / (X1 ** 4) + d2 * (w_iv(d2) ** 2) / (X2 ** 4) < two_d_bound:
            continue
        if (b1 - a1 - (b2 - a2)).mid() > ZERO:
            m = HALF * (a1 + b1)
            st2.append((a1, m, a2, b2))
            st2.append((m, b1, a2, b2))
        else:
            m = HALF * (a2 + b2)
            st2.append((a1, b1, a2, m))
            st2.append((a1, b1, m, b2))

    tail_d3 = Fraction(5400, 10000) + Fraction(1, 125) + Fraction(1, 1029)
    assert tail_d3 < C0_Q / 2

    target_half = C0_ARB / TWO
    stack = [(ZERO, FOUR, ZERO, FOUR, ZERO, FOUR)]
    boxes = 0
    while stack:
        a1, b1, a2, b2, a3, b3 = stack.pop()
        boxes += 1
        d1 = a1.union(b1)
        d2 = a2.union(b2)
        d3 = a3.union(b3)
        X1 = ONE.max(d1)
        X2 = X1 + d1.max(d2)
        X3 = X2 + d2.max(d3)
        val = (
            d1 * (w_iv(d1) ** 2) / (X1 ** 4)
            + d2 * (w_iv(d2) ** 2) / (X2 ** 4)
            + d3 * (w_iv(d3) ** 2) / (X3 ** 4)
            + ONE / (THREE * ((X3 + HALF * d3) ** 3))
        )
        if val < target_half:
            continue
        idx = largest_dim([b1 - a1, b2 - a2, b3 - a3])
        if idx == 0:
            m = HALF * (a1 + b1)
            stack.append((a1, m, a2, b2, a3, b3))
            stack.append((m, b1, a2, b2, a3, b3))
        elif idx == 1:
            m = HALF * (a2 + b2)
            stack.append((a1, b1, a2, m, a3, b3))
            stack.append((a1, b1, m, b2, a3, b3))
        else:
            m = HALF * (a3 + b3)
            stack.append((a1, b1, a2, b2, a3, m))
            stack.append((a1, b1, a2, b2, m, b3))
    return boxes


# =========================================================================
# THEOREM 1 — LEMMA B (Renormalized Out + In over r = sqrt(s) in [0,1], tau in [0,1])
# =========================================================================
def g_pt(d: arb, s0: arb) -> arb:
    """Exact monotone increasing upper bound on d * w_gamma(d) * w_gamma(s * d)
    for d >= 0, s >= s0. Proof: for all x > 0, x w'(x)/w(x) >= -gamma/(4(1-gamma)) = -29/284,
    so d/dd [d w(d) w(sd)] / (w(d) w(sd)) >= 1 - 29/142 = 113/142 > 0 strictly!
    """
    return d * w_pt(d) * w_pt(s0 * d)


def ub_out_3(a0: arb, a1: arb, s0: arb, renorm: bool, splits: int = 80) -> arb:
    """Rigorous upper bound on Out_3(alpha, s) (or Out_3_hat if renorm=True) for alpha in [a0,a1], s >= s0."""
    def eval_box(d1: arb, d2: arb, d3: arb) -> arb:
        p1, q1 = arb(d1.lower()), arb(d1.upper())
        p2, q2 = arb(d2.lower()), arb(d2.upper())
        p3, q3 = arb(d3.lower()), arb(d3.upper())
        X2_lo = ONE + p1.max(p2)
        X3_lo = X2_lo + p2.max(p3)
        tail = I_out_renorm_ub(X3_lo + HALF * p3, a0, a1) if renorm else I_out_ub(X3_lo + HALF * p3, a0)
        return (
            g_pt(q1, s0) / ((ONE + a0) ** 2)
            + g_pt(q2, s0) / ((X2_lo ** 2) * ((ONE + a0 * X2_lo) ** 2))
            + g_pt(q3, s0) / ((X3_lo ** 2) * ((ONE + a0 * X3_lo) ** 2))
            + tail
        )

    return best_first_max_3d(eval_box, (ZERO, ONE, ZERO, ONE, ZERO, ONE), splits)


def ub_in_m1_side(a0: arb, a1: arb, s0: arb, R_hi: arb = None) -> arb:
    """Rigorous upper bound on a single interior point x >= max(1, d), x <= min(1/(2a), R_hi)."""
    if a0 > HALF:
        return ZERO
    if R_hi is not None and R_hi < ONE:
        return ZERO
    a_eff = a1.min(HALF)
    # By strict monotonicity of g_s(d), max_{d in [0,1]} g_s(d) = g_s(1) = (1 - gamma) * w(s0)!
    c_le1 = (ONE - GAMMA) * w_pt(s0)
    v_le1 = c_le1 / ((ONE - a_eff) ** 2)
    v_gt1 = c_le1 * (ONE / ((ONE - a_eff) ** 2)).max(arb(8) * a_eff)
    return v_le1.max(v_gt1)


def ub_in_m12_side(a0: arb, a1: arb, s0: arb, d_cap_hi: arb, R_cap_hi: arb = None, splits: int = 50) -> arb:
    """Rigorous upper bound on 1 or 2 points on this side (paired with unrenormalized Out)."""
    if a0 > HALF or d_cap_hi <= ZERO:
        return ZERO
    if R_cap_hi is not None and R_cap_hi < ONE:
        return ZERO
    d1_top = TWO.min(d_cap_hi)

    def f_in_ub(X_lo: arb) -> arb:
        denom_1m = HALF.max(ONE - a1 * X_lo)
        return ONE / ((X_lo ** 2) * (denom_1m ** 2))

    ub_extra = ZERO
    if d_cap_hi >= TWO and a0 <= arb(1) / FOUR:
        a2 = a1.min(arb(1) / FOUR)
        ub_extra = ub_extra.max((ONE - GAMMA) * w_pt(TWO * s0) * (HALF / ((ONE - TWO * a2) ** 2)).max(arb(8) * a2))
    if d_cap_hi >= TWO and a0 <= arb(1) / arb(8):
        a4 = a1.min(arb(1) / arb(8))
        v1 = (ONE - GAMMA) * w_pt(TWO * s0) * (HALF / ((ONE - TWO * a4) ** 2)).max(arb(8) * a4)
        v2 = (ONE - GAMMA) * w_pt(s0) * ((ONE / FOUR) / ((ONE - FOUR * a4) ** 2)).max(arb(8) * a4)
        ub_extra = ub_extra.max(v1 + v2)
    if a0 <= arb(1) / arb(6):
        a3 = a1.min(arb(1) / arb(6))
        v1 = (ONE - GAMMA) * w_pt(s0) * (ONE / ((ONE - a3) ** 2)).max(HALF / ((ONE - TWO * a3) ** 2))
        v2 = (ONE - GAMMA) * w_pt(TWO * s0) * ((ONE / THREE) / ((ONE - THREE * a3) ** 2)).max(arb(8) * a3)
        ub_extra = ub_extra.max(v1 + v2)

    def eval_box(d1: arb, d2: arb) -> arb:
        p1, q1 = arb(d1.lower()), arb(d1.upper())
        p2, q2 = arb(d2.lower()), arb(d2.upper())
        X1_lo = ONE.max(p1)
        if a0 * X1_lo > HALF or (R_cap_hi is not None and X1_lo > R_cap_hi):
            return ZERO
        T1 = g_pt(q1, s0) * f_in_ub(X1_lo)
        X2_lo = X1_lo + p1.max(p2)
        if a0 * X2_lo <= HALF and (R_cap_hi is None or X2_lo <= R_cap_hi):
            T2 = g_pt(q2, s0) * f_in_ub(X2_lo)
            return T1 + T2
        return T1

    ub_main = best_first_max_2d(eval_box, (ZERO, d1_top, ZERO, TWO), splits)
    return ub_main.max(arb(ub_extra.upper()))


def best_first_max_2d_multi(eval_box, domains, max_splits: int) -> arb:
    """Best-first branch-and-bound on a list of 2D boxes returning a 100% rigorous upper bound."""
    heap = []
    seq = 0
    for c in domains:
        vc = eval_box(c[0].union(c[1]), c[2].union(c[3]))
        heapq.heappush(heap, (arb_upper_key(vc), seq, vc, *c))
        seq += 1
    for _ in range(max_splits):
        _, _, _, a1, b1, a2, b2 = heapq.heappop(heap)
        if (b1 - a1 - (b2 - a2)).mid() >= ZERO:
            m = HALF * (a1 + b1)
            children = [(a1, m, a2, b2), (m, b1, a2, b2)]
        else:
            m = HALF * (a2 + b2)
            children = [(a1, b1, a2, m), (a1, b1, m, b2)]
        for c in children:
            vc = eval_box(c[0].union(c[1]), c[2].union(c[3]))
            heapq.heappush(heap, (arb_upper_key(vc), seq, vc, *c))
            seq += 1
    ub = heap[0][2]
    for item in heap[1:]:
        ub = ub.max(item[2])
    return arb(ub.upper())


def ub_in_mge3_renorm(a0: arb, a1: arb, s0: arb, d_cap_hi: arb, R_cap_hi: arb = None, splits: int = 120) -> arb:
    """Rigorous 2D upper bound on In_side_hat = T1 + T2 + T3 + I_in_hat(X3, a) for m_side >= 3.
    EXACT ANALYTIC REDUCTION (d_3^* = d_2):
      For d_3 <= d_2: X_3 = X_2 + d_2 is independent of d_3 and g_s(d_3) is strictly increasing => max at d_3 = d_2.
      For d_3 >= d_2: X_3 = X_2 + d_3 and d/d(d_3)[g_s(d_3) f_in(X_3) + I_in(X_3)]
                      = (g_s'(d_3) - 1) f_in(X_3) + g_s(d_3) f_in'(X_3) < 0 (since g_s' <= 1 and f_in' < 0) => max at d_3 = d_2!
    Paired with Out_3_hat (renorm=True) so +/- (2a ln(1/a) - 3a) cancel identically!
    """
    if a0 > HALF or d_cap_hi <= ZERO:
        return -arb(100)
    if R_cap_hi is not None and R_cap_hi < ONE:
        return -arb(100)
    d1_top = TWO.min(d_cap_hi)

    ub_extra = -arb(100)
    if a0 <= arb(1) / arb(8) and d_cap_hi >= TWO:
        a2 = a1.min(arb(1) / arb(8))
        v_d1 = (
            (ONE - GAMMA) * w_pt(TWO * s0) * (HALF / ((ONE - TWO * a2) ** 2)).max(arb(8) * a2)
            + I_in_renorm_ub(TWO, a0, a1)
        )
        ub_extra = ub_extra.max(v_d1)
    if a0 <= arb(1) / arb(10):
        a3 = a1.min(arb(1) / arb(10))
        t1_max = (ONE - GAMMA) * w_pt(s0) * (ONE / ((ONE - a3) ** 2)).max(HALF / ((ONE - TWO * a3) ** 2))
        v_d2 = (
            t1_max
            + (ONE - GAMMA) * w_pt(TWO * s0) * ((ONE / THREE) / ((ONE - THREE * a3) ** 2)).max(arb(8) * a3)
            + I_in_renorm_ub(THREE, a0, a1)
        )
        ub_extra = ub_extra.max(v_d2)

    def f_in_ub(X_lo: arb) -> arb:
        denom_1m = HALF.max(ONE - a1 * X_lo)
        return ONE / ((X_lo ** 2) * (denom_1m ** 2))

    def eval_box(d1: arb, d2: arb) -> arb:
        p1, q1 = arb(d1.lower()), arb(d1.upper())
        p2, q2 = arb(d2.lower()), arb(d2.upper())
        X1_lo = ONE.max(p1)
        X2_lo = X1_lo + p1.max(p2)
        X3_lo = X2_lo + p2
        if a0 * X3_lo > HALF or (R_cap_hi is not None and X3_lo > R_cap_hi):
            return -arb(100)
        if p1 >= ONE:
            T1 = (ONE - GAMMA) * w_pt(s0 * p1) / (p1 * (HALF.max(ONE - a1 * q1) ** 2))
        else:
            T1 = g_pt(q1, s0) * f_in_ub(X1_lo)
        T23 = g_pt(q2, s0) * (f_in_ub(X2_lo) + f_in_ub(X3_lo))
        return T1 + T23 + I_in_renorm_ub(X3_lo, a0, a1)

    doms = [(ZERO, ONE.min(d1_top), ZERO, ONE), (ZERO, ONE.min(d1_top), ONE, TWO)]
    if d1_top > ONE:
        doms.append((ONE, d1_top, ZERO, TWO))
    ub_main = best_first_max_2d_multi(eval_box, doms, splits)
    return ub_main.max(arb(ub_extra.upper()))


def certify_side_1d_range(s0: arb, d_cap_fn, a_lo: arb, a_hi: arb, target: arb, stats=None) -> bool:
    """Certify Tot_side(a, s0) < target for ALL a in [a_lo, a_hi] via pure 1D adaptive bisection on a!"""
    if a_hi <= a_lo:
        out0 = ub_out_3(a_lo, a_lo, s0, renorm=False, splits=500)
        in0 = ub_in_mge3_renorm(a_lo, a_lo, s0, d_cap_fn(a_lo), None, splits=280)
        v0 = out0 + in0
        if stats is not None:
            stats["max_ub"] = arb(v0.upper())
        return v0 < target

    span = a_hi - a_lo
    if span <= arb(1) / arb(32):
        n0 = 2
    elif span <= arb(1) / arb(8):
        n0 = 4
    elif span <= arb(1) / arb(4):
        n0 = 8
    else:
        n0 = 12
    # Push in reverse order so leftmost interval (near a=0, tightest!) is checked FIRST!
    stack = [(a_lo + span * arb(k) / arb(n0), a_lo + span * arb(k + 1) / arb(n0)) for k in range(n0 - 1, -1, -1)]
    iters = 0
    max_ub_seen = -arb(100)
    while stack:
        a0, a1 = stack.pop()
        iters += 1
        if iters > 80:
            return False
        d_cap = d_cap_fn(a0)
        passed = False
        narrow = (a1 - a0) <= arb(1) / arb(30)
        tiers = ((120, 70), (650, 320)) if narrow else ((100, 60), (400, 200))
        margins = (arb(30) / arb(100), ZERO)
        # m_side = 1, 2 (and m_side = 0 since in_12 >= 0) uses UNRENORMALIZED Out_3 (zero counterterm cancellation)!
        out_raw_fast = ub_out_3(a0, a1, s0, renorm=False, splits=60)
        in_12 = ub_in_m12_side(a0, a1, s0, d_cap, None, splits=45)
        tot_12 = out_raw_fast + in_12
        if not (tot_12 < target):
            # Retry m_side=1,2 with tighter splits before giving up
            out_raw_fast = ub_out_3(a0, a1, s0, renorm=False, splits=250)
            in_12 = ub_in_m12_side(a0, a1, s0, d_cap, None, splits=120)
            tot_12 = out_raw_fast + in_12
        cell_ub = arb(tot_12.upper())
        if tot_12 < target:
            for ti, (sp_o, sp_i) in enumerate(tiers):
                in_3 = ub_in_mge3_renorm(a0, a1, s0, d_cap, None, splits=sp_i)
                if (in_3 + arb(50)).mid() <= ZERO:
                    passed = True
                    break
                out_ren = ub_out_3(a0, a1, s0, renorm=True, splits=sp_o)
                tot = out_ren + in_3
                if tot < target:
                    cell_ub = cell_ub.max(arb(tot.upper()))
                    passed = True
                    break
                if (tot - target - margins[ti]).mid() > ZERO:
                    break
        if passed:
            max_ub_seen = max_ub_seen.max(cell_ub)
            continue
        am = HALF * (a0 + a1)
        stack.append((a0, am))
        stack.append((am, a1))
    if stats is not None:
        stats["max_ub"] = max_ub_seen
    return True


def certify_side_1d(s0: arb, d_cap_fn, a_hi: arb, target: arb, stats=None) -> bool:
    return certify_side_1d_range(s0, d_cap_fn, ZERO, a_hi, target, stats=stats)


def certify_m1_side_1d(s0: arb, a_hi: arb, target: arb) -> bool:
    """Certify Out_3(a, s0) + In_{m=1}(a, s0) < target for ALL a in [0, a_hi]."""
    if a_hi <= ZERO:
        return (ub_out_3(ZERO, ZERO, s0, renorm=False, splits=200) + ub_in_m1_side(ZERO, ZERO, s0)) < target
    n0 = 8
    stack = [(a_hi * arb(k) / arb(n0), a_hi * arb(k + 1) / arb(n0)) for k in range(n0)]
    iters = 0
    while stack:
        a0, a1 = stack.pop()
        iters += 1
        if iters > 200:
            return False
        v = ub_out_3(a0, a1, s0, renorm=False, splits=80) + ub_in_m1_side(a0, a1, s0)
        if v < target:
            continue
        am = HALF * (a0 + a1)
        stack.append((a0, am))
        stack.append((am, a1))
    return True


def verify_lemma_B():
    """Certify R(s, tau) < B(s) over ALL (r, tau) in [0, 1]^2 via exact 1D decoupling!
    For every r in [r0, r1] (s = r^2 in [s0, s1]):
      - Case A (L < 1 + rho): 0 interior points -> covered by Out_A(0, s0) and Out_B(0, 1).
      - Case m = 1: single interior point on Side A or Side B (the other side has ONLY Out).
      - Case m >= 2:
          Side A: alpha = s*tau in [0, min(1/2, s1/(1+s0))], d_1 <= 1/alpha - 1 - 1/s1.
          Side B: tau in [0, 1/2], e_1 <= 1/tau - 1 - s0.
        Certified via two independent 1D interval sweeps (ZERO (s1 - s0)*tau wrapping!).
    """
    def B_r(r: arb) -> arb:
        k_s = TWO * r / (ONE + r * r)
        return CK_ARB * k_s + CR_ARB * (ONE - k_s)

    # Step 1: Certify Side B (s = 1) ONCE:
    #   On tau in [0, 3/10], d_cap_B >= 2 for ALL s in [0, 1], so certify Tot_B < 2085/1000 ONCE!
    #   On tau in [3/10, 1/2], certify the 7 monotone regimes in r0 (takes <0.1s each!).
    out_B0 = ub_out_3(ZERO, ZERO, ONE, renorm=False, splits=500)
    assert out_B0 < arb(103) / arb(100)
    t_split = arb(3) / arb(10)
    st_b0 = {}
    assert certify_side_1d_range(ONE, lambda t0: TWO, ZERO, t_split, arb(2085) / arb(1000), stats=st_b0), "Side B [0, 0.3] failed"
    ub_regimes = [
        (arb(0), arb(255) / arb(100)),
        (arb(2) / arb(16), arb(253) / arb(100)),
        (arb(4) / arb(16), arb(244) / arb(100)),
        (arb(5) / arb(16), arb(236) / arb(100)),
        (arb(6) / arb(16), arb(226) / arb(100)),
        (arb(7) / arb(16), arb(216) / arb(100)),
        (arb(8) / arb(16), arb(2085) / arb(1000)),
    ]
    regime_stats = []
    for r_cut, u_b_tgt in ub_regimes:
        s_cut = r_cut * r_cut
        st_reg = {}
        assert certify_side_1d_range(
            ONE,
            lambda t0, sc=s_cut: ((ONE - t0) / t0 - sc).max(ZERO),
            t_split,
            HALF,
            u_b_tgt,
            stats=st_reg,
        ), f"Side B [0.3, 0.5] failed at r_cut={r_cut}, tgt={u_b_tgt}"
        regime_stats.append((r_cut, u_b_tgt, st_reg["max_ub"], u_b_tgt - st_reg["max_ub"]))
    U_B_m1 = arb(260) / arb(100)
    assert certify_m1_side_1d(ONE, HALF, U_B_m1)

    def lookup_U_B(r0: arb) -> arb:
        res = ub_regimes[0][1]
        for r_cut, u_b_tgt in ub_regimes:
            if r0 >= r_cut:
                res = u_b_tgt
        return res

    # Step 2: 1D adaptive bisection over r in [0, 1]!
    # Fine grid near r=0 where B'(r) = -2(cR - cK) is steepest, coarser near r=1 where B'(r) -> 0.
    r_pts = (
        [arb(k) / arb(64) for k in range(32)]
        + [arb(k) / arb(32) for k in range(16, 24)]
        + [arb(k) / arb(16) for k in range(12, 17)]
    )
    stack = [(r_pts[i], r_pts[i + 1]) for i in range(len(r_pts) - 1)]
    r_slices = 0
    certified_slices = []

    while stack:
        r0, r1 = stack.pop()
        r_slices += 1
        assert r_slices <= 400, f"Too many r-slices in Lemma B at {(r0, r1)}"
        s0 = r0 * r0
        s1 = r1 * r1
        B_lo = B_r(r1)
        U_B = lookup_U_B(r0)

        # Maximum allowed Tot_A on [r0, r1] so that (2/(1+s))*Tot_A + (2s/(1+s))*U_B < B_lo for ALL s in [s0, s1]!
        T_A = (HALF * (ONE + s0) * B_lo - s0 * U_B).min(HALF * (ONE + s1) * B_lo - s1 * U_B)

        # Fast pre-check at a = 0 (takes ~5ms): if Tot_A(0, s0) >= T_A, immediately bisect r!
        if T_A <= ZERO:
            rm = HALF * (r0 + r1)
            stack.append((r0, rm))
            stack.append((rm, r1))
            continue
        tot_A0_fast = ub_out_3(ZERO, ZERO, s0, renorm=False, splits=650) + ub_in_mge3_renorm(ZERO, ZERO, s0, TWO, None, splits=320)
        if not (tot_A0_fast < T_A):
            rm = HALF * (r0 + r1)
            stack.append((r0, rm))
            stack.append((rm, r1))
            continue

        # Similarly for m = 1 on Side A (Side B only has out_B0!):
        T_A_m1 = (HALF * (ONE + s0) * B_lo - s0 * out_B0).min(HALF * (ONE + s1) * B_lo - s1 * out_B0)

        # Check m = 1 on Side B (and m = 0 since out_B0 <= U_B_m1): (2/(1+s))*Out_A(0, s0) + (2s/(1+s))*U_B_m1 < B_lo
        out_A0 = ub_out_3(ZERO, ZERO, s0, renorm=False, splits=200)
        R_m1_B = (
            ((TWO / (ONE + s0)) * out_A0 + (TWO * s0 / (ONE + s0)) * U_B_m1)
            .max((TWO / (ONE + s1)) * out_A0 + (TWO * s1 / (ONE + s1)) * U_B_m1)
        )

        a_hi = HALF.min(s1 / (ONE + s0))

        def d_cap_A(a0: arb) -> arb:
            if a0 == ZERO or s1 == ZERO:
                return TWO
            return (ONE / a0 - ONE - ONE / s1).max(ZERO)

        st_a = {}
        ok_m2 = (T_A > ZERO) and certify_side_1d(s0, d_cap_A, a_hi, T_A, stats=st_a)
        ok_m1 = (R_m1_B < B_lo) and (T_A_m1 > ZERO) and certify_m1_side_1d(s0, a_hi, T_A_m1)

        if ok_m2 and ok_m1:
            tot_a_ub = st_a["max_ub"]
            R_ub = (
                ((TWO / (ONE + s0)) * tot_a_ub + (TWO * s0 / (ONE + s0)) * U_B)
                .max((TWO / (ONE + s1)) * tot_a_ub + (TWO * s1 / (ONE + s1)) * U_B)
            ).max(R_m1_B)
            certified_slices.append((r0, r1, B_lo, R_ub, B_lo - R_ub, T_A - tot_a_ub))
            continue

        rm = HALF * (r0 + r1)
        stack.append((r0, rm))
        stack.append((rm, r1))

    return r_slices, {"out_B0": out_B0, "side_B_low": st_b0["max_ub"], "regimes": regime_stats, "slices": certified_slices}


# =========================================================================
# THEOREM 1 — QUADRATIC REDUCTION OVER ALL K_t in [0, pi^2/3]
# =========================================================================
def verify_theorem1_quadratic():
    K_max = (PI ** 2) / THREE
    U_cert = arb(U_CERT_Q.numerator) / arb(U_CERT_Q.denominator)
    C1_cert = arb(C1_CERT_Q.numerator) / arb(C1_CERT_Q.denominator)
    N_sub = 256
    h = K_max / arb(N_sub)
    U_max_ub = ZERO
    for i in range(N_sub):
        K_iv = (arb(i) * h).union(arb(i + 1) * h)
        b_iv = TWO * GAMMA * K_iv + CR_ARB
        disc_iv = CR_ARB ** 2 + FOUR * C0_ARB + FOUR * (GAMMA * CR_ARB + CK_ARB - CR_ARB) * K_iv
        U_iv = HALF * (b_iv + disc_iv.sqrt())
        assert U_iv < U_cert, f"Quadratic bound failed at i={i}: {U_iv} vs {U_cert}"
        if (U_iv - U_max_ub).mid() > ZERO:
            U_max_ub = U_iv
    C1_ub = (K_max + TWO * U_cert).sqrt()
    assert C1_ub < C1_cert, f"C1 bound failed: {C1_ub} vs {C1_cert}"
    preiss_U = K_max * (ONE + (arb(6) / arb(5)).sqrt())
    preiss_C1 = PI * (ONE + (TWO / THREE) * (arb(6) / arb(5)).sqrt()).sqrt()
    assert U_cert < preiss_U
    assert C1_cert < preiss_C1
    return U_max_ub, C1_ub, preiss_U, preiss_C1


# =========================================================================
# THEOREM 2 — MULTI-ATOM MELLIN-TOEPLITZ LOWER BOUND FOR C_1
# =========================================================================
def verify_theorem2(certs):
    two_pi = TWO * PI
    two_pi_c = acb(two_pi)
    results = []
    for entry in certs["thm2"]:
        K = entry["K"]
        mu_num = entry["mu_num"]
        mu_den = entry["mu_den"]
        z_re = entry["z_re"]
        z_im = entry["z_im"]
        mu_arb = arb(mu_num) / arb(mu_den)
        assert mu_arb > PI

        norm2_int = sum(r * r + c * c for r, c in zip(z_re, z_im))
        h0_sum = arb(0)
        for m in range(K):
            rm, cm = z_re[m], z_im[m]
            for n in range(m + 1, K):
                num_mn = 2 * (cm * z_re[n] - rm * z_im[n])
                h0_sum += arb(num_mn) / arb(n - m)

        inv_sqrt_k = [arb(k).rsqrt() for k in range(1, K + 1)]
        zk_acb = [acb(arb(z_re[k]) * inv_sqrt_k[k], arb(z_im[k]) * inv_sqrt_k[k]) for k in range(K)]
        zk_bar = [acb(arb(z_re[k]) * inv_sqrt_k[k], -arb(z_im[k]) * inv_sqrt_k[k]) for k in range(K)]
        freq_acb = [acb(ZERO, -arb(k).log() / two_pi) for k in range(1, K + 1)]
        mu_m_pi = acb(mu_arb - PI)

        def integrand(s_c, analytic):
            es = s_c.exp()
            em = (-s_c).exp()
            L_c = (es - acb(1)).log(analytic=analytic)
            f1 = acb(0)
            f2 = acb(0)
            for k in range(K):
                e_m = (freq_acb[k] * L_c).exp()
                f1 += zk_acb[k] * e_m
                f2 += zk_bar[k] / e_m
            return f1 * f2 * em / (mu_m_pi + two_pi_c * em)

        tol_arb = arb(1) / arb(10 ** 10)
        I1 = acb.integral(integrand, acb(arb(1) / arb(10000)), acb(2), rel_tol=tol_arb)
        I2 = acb.integral(integrand, acb(2), acb(26), rel_tol=tol_arb)
        I_tot = (I1 + I2).real
        rq = (h0_sum + I_tot) / arb(norm2_int)
        assert rq > mu_arb, f"Theorem 2 failed at K={K}: RQ={rq} <= {mu_arb}"
        results.append((K, mu_arb, rq))
    return results


# =========================================================================
# THEOREM 3 — CONTINUUM SCHUR COMPLEMENT LOWER BOUND FOR C(1/2)
# =========================================================================
def verify_theorem3(certs):
    c3 = certs["thm3"]
    K = c3["K"]
    A_arb = arb(c3["A_num"]) / arb(c3["A_den"])
    B_arb = arb(c3["B_num"]) / arb(c3["B_den"])
    lam_cert = arb(c3["lam_num"]) / arb(c3["lam_den"])
    tau_scale = arb(c3["tau_scale"])
    tau = [arb(x) / tau_scale for x in c3["tau_int"]]

    def cot(x: arb) -> arb:
        return x.cos() / x.sin()

    def csc2(x: arb) -> arb:
        return ONE / (x.sin() ** 2)

    u1 = PI * (ONE - B_arb)
    u2 = PI

    def exact_G(k: int, j: int) -> arb:
        a = PI * arb(k) * A_arb
        b = PI * arb(j) * A_arb
        if k == j:
            def F(u: arb) -> arb:
                t = u - a
                return -(ONE / THREE) * cot(t) * (csc2(t) + TWO)
            return (A_arb ** 3) * (F(u2) - F(u1)) / PI
        else:
            def F(u: arb) -> arb:
                sa = abs((u - a).sin())
                sb = abs((u - b).sin())
                return (-cot(u - a) - cot(u - b) - TWO * cot(b - a) * (sb / sa).log()) / ((b - a).sin() ** 2)
            return (A_arb ** 3) * (F(u2) - F(u1)) / PI

    D = [[ZERO] * K for _ in range(K)]
    G = [[ZERO] * K for _ in range(K)]
    for k in range(1, K + 1):
        for j in range(1, K + 1):
            if k == j:
                D[k - 1][j - 1] = (A_arb ** 2) / THREE
            else:
                D[k - 1][j - 1] = (A_arb ** 2) / ((PI * arb(k - j) * A_arb).sin() ** 2)
            G[k - 1][j - 1] = exact_G(k, j)

    norm2 = sum(x * x for x in tau)
    quad_D = sum(tau[i] * D[i][j] * tau[j] for i in range(K) for j in range(K))
    quad_G = sum(tau[i] * G[i][j] * tau[j] for i in range(K) for j in range(K))
    rq = (quad_D + quad_G / (FOUR * (lam_cert - ONE / THREE))) / norm2
    yangjit_old = arb(35047) / arb(100000)
    assert rq > lam_cert and lam_cert > yangjit_old
    c12_lb = lam_cert * (PI ** 2)
    sqrt_lb = (PI ** 2 / THREE + TWO * c12_lb).sqrt()
    return lam_cert, rq, c12_lb, sqrt_lb


# =========================================================================
# THEOREM 4 — EXACT 1D PHASE-TRANSITION EXTREMIZERS (EXACT-Q!)
# =========================================================================
def verify_theorem4():
    def S_g(g: Fraction, k: int) -> Fraction:
        return (1 - g) * sum((Fraction(1, j * j) for j in range(1, k + 1)), Fraction(0)) + Fraction(1, k + 1)

    for g in (Fraction(1, 5), Fraction(1, 4), Fraction(29, 100), Fraction(3, 10), Fraction(2, 5)):
        for k in range(1, 15):
            lhs = S_g(g, k) - S_g(g, k - 1)
            rhs = (Fraction(1) - g * (k + 1)) / Fraction(k * k * (k + 1))
            assert lhs == rhs
    for k in range(1, 9):
        g_crit = Fraction(1, k + 1)
        assert S_g(g_crit, k) == S_g(g_crit, k - 1)
    assert S_g(GAMMA_Q, 2) > S_g(GAMMA_Q, 1)
    assert S_g(GAMMA_Q, 2) > S_g(GAMMA_Q, 3)
    assert S_g(GAMMA_Q, 2) == Fraction(293, 240)
    return S_g(GAMMA_Q, 2)


def main():
    t_start = time.time()
    here = Path(__file__).resolve()
    ast_tuple = run_ast_self_audit(here)
    print(f"[AST_AUDIT] PASS tuple={ast_tuple}", flush=True)

    certs = json.loads((here.parent / "certificates.json").read_text(encoding="utf-8"))

    t1 = time.time()
    boxesA = verify_lemma_A()
    print(f"[THM1_LEMMA_A] PASS c0 <= {C0_Q} ({boxesA} boxes, {time.time() - t1:.2f}s)", flush=True)

    t2 = time.time()
    r_slices, info_b = verify_lemma_B()
    min_margin = min((sl[4] for sl in info_b["slices"]), key=lambda x: arb_upper_key(-x))
    print(f"[THM1_LEMMA_B] PASS cK <= {CK_Q}, cR <= {CR_Q} ({r_slices} 1D r-slices, min_margin={min_margin.str(5)}, {time.time() - t2:.2f}s)", flush=True)
    print(f"[LEMMA_B_SIDEB] out_B0 <= {info_b['out_B0'].str(6)} (< 1.03), tau in [0,0.3] <= {info_b['side_B_low'].str(6)} (< 2.085)", flush=True)
    for r_cut, tgt, ub_v, marg in info_b["regimes"]:
        print(f"  regime r0>={r_cut.str(5)}: max_ub={ub_v.str(6)} < tgt={tgt.str(5)} (margin={marg.str(5)})", flush=True)

    U_ub, C1_ub, pU, pC1 = verify_theorem1_quadratic()
    print(f"[THM1_FINAL]   PASS C(1/2) <= {U_ub} < {U_CERT_Q} (Preissmann {pU})", flush=True)
    print(f"[THM1_FINAL]   PASS C_1    <= {C1_ub} < {C1_CERT_Q} (Preissmann {pC1})", flush=True)

    t3 = time.time()
    res2 = verify_theorem2(certs)
    for K, mu_a, rq in res2:
        exc = mu_a - PI
        print(f"[THM2_K={K:3d}]  PASS C_1 > {mu_a} (RQ={rq}, excess={exc})", flush=True)
    print(f"[THM2_TIME]    {time.time() - t3:.2f}s", flush=True)

    lam_c, rq3, c12_lb, sq_lb = verify_theorem3(certs)
    print(f"[THM3_YANGJIT] PASS C(1/2)/pi^2 > {lam_c} (RQ={rq3}, C(1/2)>{c12_lb}, sqrt>{sq_lb})", flush=True)

    s4 = verify_theorem4()
    print(f"[THM4_EXACTQ]  PASS exact 1D phase transition S_{{29/100}}(2) = {s4}", flush=True)

    print(f"ALL_ZERO_FLOAT_VERIFIED in {time.time() - t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
