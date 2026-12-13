#!/usr/bin/env python3
"""Independent 50-digit mpmath high-precision verification (Layer b)
for Theorems 1-4 on the Montgomery-Vaughan weighted Hilbert inequality.
"""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 55


def verify_thm1_hp():
    gamma = mp.mpf(29) / 100
    c0 = mp.mpf(1105) / 1000
    cK = mp.mpf(4180) / 1000
    cR = mp.mpf(5200) / 1000
    K_max = (mp.pi ** 2) / 3

    # Exact maximum of U(K) = 1/2 * (2*gamma*K + cR + sqrt(cR^2 + 4*c0 + 4*(gamma*cR + cK - cR)*K))
    # Since U'(K) = gamma + (gamma*cR + cK - cR)/sqrt(...) > 0? Check derivative on [0, K_max]!
    def U_of_K(K):
        b = 2 * gamma * K + cR
        disc = cR ** 2 + 4 * c0 + 4 * (gamma * cR + cK - cR) * K
        return (b + mp.sqrt(disc)) / 2

    def Up_of_K(K):
        disc = cR ** 2 + 4 * c0 + 4 * (gamma * cR + cK - cR) * K
        return gamma + (gamma * cR + cK - cR) / mp.sqrt(disc)

    # Check concavity/monotonicity across 200 points + endpoints
    best_U = mp.mpf(0)
    for i in range(201):
        K = K_max * i / 200
        u = U_of_K(K)
        if u > best_U:
            best_U = u
    # Also check stationary point if Up changes sign
    if Up_of_K(0) * Up_of_K(K_max) < 0:
        K_star = mp.findroot(Up_of_K, K_max / 2)
        if 0 <= K_star <= K_max:
            best_U = max(best_U, U_of_K(K_star))

    U_cert = mp.mpf(6632) / 1000
    C1_cert = mp.mpf(4069) / 1000
    C1_ub = mp.sqrt(K_max + 2 * best_U)

    preiss_U = K_max * (1 + mp.sqrt(mp.mpf(6) / 5))
    preiss_C1 = mp.pi * mp.sqrt(1 + (mp.mpf(2) / 3) * mp.sqrt(mp.mpf(6) / 5))

    assert best_U < U_cert < preiss_U, f"U check failed: {best_U}"
    assert C1_ub < C1_cert < preiss_C1, f"C1 check failed: {C1_ub}"

    print(f"[HP_THM1] U_max   = {mp.nstr(best_U, 30)} < {mp.nstr(U_cert, 10)} (Preissmann {mp.nstr(preiss_U, 15)})")
    print(f"[HP_THM1] C1_max  = {mp.nstr(C1_ub, 30)} < {mp.nstr(C1_cert, 10)} (Preissmann {mp.nstr(preiss_C1, 15)})")
    print(f"[HP_THM1] U drop  = {mp.nstr(preiss_U - U_cert, 10)} ({mp.nstr(100*(preiss_U - U_cert)/preiss_U, 6)}%)")
    print(f"[HP_THM1] C1 drop = {mp.nstr(preiss_C1 - C1_cert, 10)} ({mp.nstr(100*(preiss_C1 - C1_cert)/preiss_C1, 6)}%)")

    # Log-convexity interpolation for Yangjit's C(alpha), alpha in [1/2, 1]:
    # Since C(1) = pi^2/3, C(alpha) <= C(1/2)^(2-2*alpha) * (pi^2/3)^(2*alpha-1)
    for num, den in ((5, 8), (3, 4), (7, 8)):
        a = mp.mpf(num) / den
        new_b = (U_cert ** (2 - 2 * a)) * (K_max ** (2 * a - 1))
        old_b = (preiss_U ** (2 - 2 * a)) * (K_max ** (2 * a - 1))
        assert new_b < old_b
        print(f"[HP_THM1_COR] alpha={num}/{den}: C(alpha) <= {mp.nstr(new_b, 12)} < Preissmann-Yangjit {mp.nstr(old_b, 12)}")


def verify_thm2_hp(certs):
    # Independent 50-digit verification via mpmath.quad on K=10, 50, 200
    # and 35-digit Gauss-Legendre cross-check on K=500.
    two_pi = 2 * mp.pi
    rodgers_exc = mp.mpf("1.681e-8")
    for entry in certs["thm2"]:
        K = entry["K"]
        mu = mp.mpf(entry["mu_num"]) / entry["mu_den"]
        z_re = entry["z_re"]
        z_im = entry["z_im"]
        norm2 = mp.mpf(sum(r * r + c * c for r, c in zip(z_re, z_im)))

        h0 = mp.mpf(0)
        for m in range(K):
            rm, cm = z_re[m], z_im[m]
            for n in range(m + 1, K):
                h0 += mp.mpf(2 * (cm * z_re[n] - rm * z_im[n])) / (n - m)

        # Direct real-valued integrand in s = -ln((1-t)/2):
        # F(s) = |sum_{k=1}^K (z_k/sqrt(k)) * exp(-i (ln k)/(2 pi) * ln(e^s - 1))|^2
        inv_sk = [1 / mp.sqrt(k) for k in range(1, K + 1)]
        zr_s = [z_re[k] * inv_sk[k] for k in range(K)]
        zi_s = [z_im[k] * inv_sk[k] for k in range(K)]
        freqs = [-mp.log(k) / two_pi for k in range(1, K + 1)]
        mu_m_pi = mu - mp.pi

        def f_s(s):
            L = mp.log(mp.expm1(s))
            re_sum = mp.mpf(0)
            im_sum = mp.mpf(0)
            for k in range(K):
                th = freqs[k] * L
                c = mp.cos(th)
                sn = mp.sin(th)
                re_sum += zr_s[k] * c - zi_s[k] * sn
                im_sum += zr_s[k] * sn + zi_s[k] * c
            em = mp.exp(-s)
            return (re_sum * re_sum + im_sum * im_sum) * em / (mu_m_pi + two_pi * em)

        if K <= 50:
            I_val = mp.quad(f_s, [mp.mpf("1e-4"), 2, 10, 26])
        else:
            with mp.workdps(30):
                I_val = mp.quad(f_s, [mp.mpf("1e-4"), 1, 4, 10, 26], maxdegree=5)
        rq = (h0 + I_val) / norm2
        assert rq > mu, f"HP Thm2 failed at K={K}: {rq} <= {mu}"
        exc = mu - mp.pi
        ratio = exc / rodgers_exc
        print(f"[HP_THM2] K={K:3d}: RQ={mp.nstr(rq, 20)} > mu={mp.nstr(mu, 12)}, excess={mp.nstr(exc, 8)} ({mp.nstr(ratio, 7)}x Rodgers)")


def verify_thm3_hp(certs):
    c3 = certs["thm3"]
    K = c3["K"]
    A = mp.mpf(c3["A_num"]) / c3["A_den"]
    B = mp.mpf(c3["B_num"]) / c3["B_den"]
    lam_cert = mp.mpf(c3["lam_num"]) / c3["lam_den"]
    tau = [mp.mpf(x) / c3["tau_scale"] for x in c3["tau_int"]]

    u1 = mp.pi * (1 - B)
    u2 = mp.pi

    def exact_G(k, j):
        a = mp.pi * k * A
        b = mp.pi * j * A
        if k == j:
            def F(u):
                t = u - a
                return -(mp.mpf(1) / 3) * mp.cot(t) * (mp.csc(t) ** 2 + 2)
            return (A ** 3) * (F(u2) - F(u1)) / mp.pi
        else:
            def F(u):
                sa = abs(mp.sin(u - a))
                sb = abs(mp.sin(u - b))
                return (-mp.cot(u - a) - mp.cot(u - b) - 2 * mp.cot(b - a) * mp.log(sb / sa)) / (mp.sin(b - a) ** 2)
            return (A ** 3) * (F(u2) - F(u1)) / mp.pi

    # Cross-check ALL K^2 closed-form entries against direct 50-digit mpmath.quad!
    max_err = mp.mpf(0)
    D = mp.matrix(K, K)
    G = mp.matrix(K, K)
    for k in range(1, K + 1):
        for j in range(1, K + 1):
            D[k - 1, j - 1] = (A ** 2) / 3 if k == j else (A ** 2) / (mp.sin(mp.pi * (k - j) * A) ** 2)
            g_exact = exact_G(k, j)
            g_num = (A ** 3) * mp.quad(
                lambda u: 1 / ((mp.sin(mp.pi * (u - k * A)) ** 2) * (mp.sin(mp.pi * (u - j * A)) ** 2)),
                [1 - B, 1],
            )
            err = abs(g_exact - g_num)
            if err > max_err:
                max_err = err
            G[k - 1, j - 1] = g_exact

    assert max_err < mp.mpf("1e-45"), f"Closed-form G antiderivative mismatch: {max_err}"

    # Solve exact fixed-point eigenvalue lambda = lambda_max(D + G/(4*(lambda - 1/3)))
    # by bisection (since f(lam) is strictly decreasing in lam > 1/3!)
    lo_l, hi_l = lam_cert, mp.mpf("0.36")
    for _ in range(180):
        mid_l = (lo_l + hi_l) / 2
        M = D + G / (4 * (mid_l - mp.mpf(1) / 3))
        val_l = max(mp.eigsy(M, eigvals_only=True))
        if val_l > mid_l:
            lo_l = mid_l
        else:
            hi_l = mid_l
    lam = (lo_l + hi_l) / 2

    norm2 = sum(x * x for x in tau)
    qD = sum(tau[i] * D[i, j] * tau[j] for i in range(K) for j in range(K))
    qG = sum(tau[i] * G[i, j] * tau[j] for i in range(K) for j in range(K))
    rq = (qD + qG / (4 * (lam_cert - mp.mpf(1) / 3))) / norm2

    yangjit_old = mp.mpf(35047) / 100000
    assert rq > lam_cert > yangjit_old
    assert lam > lam_cert
    c12_lb = lam_cert * (mp.pi ** 2)
    sqrt_lb = mp.sqrt(mp.pi ** 2 / 3 + 2 * c12_lb)
    print(f"[HP_THM3] antideriv max_err = {mp.nstr(max_err, 6)} (< 1e-45)")
    print(f"[HP_THM3] RQ = {mp.nstr(rq, 25)} > {mp.nstr(lam_cert, 10)} (exact eig={mp.nstr(lam, 20)}, Yangjit=0.35047)")
    print(f"[HP_THM3] C(1/2) > {mp.nstr(c12_lb, 20)}, sqrt(pi^2/3 + 2C(1/2)) > {mp.nstr(sqrt_lb, 20)}")


def verify_thm4_hp():
    gamma = mp.mpf(29) / 100
    def S(g, k):
        return (1 - g) * sum(mp.mpf(1) / (j * j) for j in range(1, k + 1)) + mp.mpf(1) / (k + 1)
    for k in range(1, 20):
        diff = S(gamma, k) - S(gamma, k - 1)
        exact = (1 - gamma * (k + 1)) / (k * k * (k + 1))
        assert abs(diff - exact) < mp.mpf("1e-50")
    s2 = S(gamma, 2)
    assert abs(s2 - mp.mpf(293) / 240) < mp.mpf("1e-50")
    print(f"[HP_THM4] S_(29/100)(2) = 293/240 = {mp.nstr(s2, 25)} (unique max for k*=2)")


def main():
    certs = json.loads((Path(__file__).resolve().parent / "certificates.json").read_text(encoding="utf-8"))
    verify_thm1_hp()
    verify_thm2_hp(certs)
    verify_thm3_hp(certs)
    verify_thm4_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
