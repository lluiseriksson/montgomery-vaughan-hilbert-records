#!/usr/bin/env python3
"""Adversarial & negative-control test suite (Layer c, pytest -W error)
for the Montgomery-Vaughan weighted Hilbert inequality world records.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def w_gamma_np(x, gamma=0.29):
    x = np.asarray(x, dtype=float)
    return np.where(x >= 1.0, 1.0 - gamma, 1.0 - 2.0 * gamma * np.sqrt(np.maximum(x, 0.0)) + gamma * x)


def build_matrices(lam, gamma=0.29):
    """Build exact delta, M, K, and A_gamma for an increasing real sequence lam."""
    lam = np.asarray(lam, dtype=float)
    N = len(lam)
    gaps = np.diff(lam)
    delta = np.empty(N, dtype=float)
    delta[0] = gaps[0]
    delta[-1] = gaps[-1]
    if N > 2:
        delta[1:-1] = np.minimum(gaps[:-1], gaps[1:])
    diff = lam[:, None] - lam[None, :]
    np.fill_diagonal(diff, np.inf)
    inv_d2 = 1.0 / (diff * diff)
    M = 0.5 * np.sqrt(delta[:, None] * delta[None, :]) * (delta[:, None] + delta[None, :]) * inv_d2
    K = (delta[:, None] * delta[None, :]) * inv_d2
    ratio = delta[None, :] / delta[:, None]
    A = (delta[:, None] ** 1.5) * (delta[None, :] ** 0.5) * inv_d2 * w_gamma_np(ratio, gamma)
    np.fill_diagonal(M, 0.0)
    np.fill_diagonal(K, 0.0)
    np.fill_diagonal(A, 0.0)
    return delta, M, K, A


def test_ast_zero_float_purity():
    script = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.run_ast_self_audit(script) == (0, 0, 0)


def test_kernel_splitting_identity_and_negative_control():
    rng = np.random.default_rng(20261213)
    for gamma in (0.0, 0.25, 0.29, 0.45):
        gaps = np.exp(rng.uniform(-4.0, 4.0, size=60))
        lam = np.cumsum(gaps)
        _, M, K, A = build_matrices(lam, gamma=gamma)
        sym = 0.5 * (A + A.T)
        np.testing.assert_allclose(sym, M - gamma * K, rtol=1e-13, atol=1e-13)
        assert np.all(A >= 0.0)
        assert np.all(M - K >= -1e-15)

    # Negative control: perturbing w_gamma breaks the exact splitting identity
    x = np.array([0.2, 0.5, 0.8])
    lhs_true = w_gamma_np(x, 0.29) + x * w_gamma_np(1.0 / x, 0.29)
    rhs_true = 1.0 + x - 2.0 * 0.29 * np.sqrt(x)
    np.testing.assert_allclose(lhs_true, rhs_true, rtol=1e-14, atol=1e-14)
    lhs_bad = (w_gamma_np(x, 0.29) + 0.05) + x * (w_gamma_np(1.0 / x, 0.29) + 0.05)
    assert np.all(np.abs(lhs_bad - rhs_true) > 0.05)


def test_lemma_A_and_B_on_adversarial_sequences():
    c0 = float(vzf.C0_Q)
    cK = float(vzf.CK_Q)
    cR = float(vzf.CR_Q)
    rng = np.random.default_rng(777)

    sequences = [
        np.arange(1, 80, dtype=float),                                      # uniform lattice
        1.15 ** np.arange(50, dtype=float),                                 # geometric
        np.concatenate([-np.arange(1, 30)[::-1], [0.0], np.arange(1, 30)]), # symmetric uniform
        np.cumsum(np.exp(rng.uniform(-3.0, 3.0, size=70))),                 # multi-scale random
        np.sort(np.concatenate([                                            # bimodal cluster + continuum
            -np.linspace(3.0, 30.0, 120),
            [-2.0, -1.0, 0.0, 1.0, 2.0],
            np.linspace(3.0, 30.0, 120),
        ])),
        np.sort(np.concatenate([                                            # L = 1 + rho + eps
            [-3.0, -2.0, -1.0, 0.0, 1.0, 2.0, 7.0, 12.0, 17.0],
            np.linspace(1.01, 1.99, 15),
        ])),
    ]

    for lam in sequences:
        _, M, K, A = build_matrices(lam, gamma=0.29)
        AAT = A @ A.T
        diag = np.diag(AAT)
        assert np.max(diag) <= c0 + 1e-12, f"Lemma A exceeded: {np.max(diag)}"
        off = AAT.copy()
        np.fill_diagonal(off, 0.0)
        bound = cK * K + cR * (M - K)
        assert np.all(off <= bound + 1e-11), f"Lemma B exceeded: max diff {np.max(off - bound)}"


def test_negative_controls_tightened_constants_refuted():
    # 1. Refute false diagonal bound c0 = 1.00 using symmetric k=1 + dense cloud
    cloud = np.linspace(2.0, 40.0, 1200)
    lam_diag = np.sort(np.concatenate([-cloud, [-1.0, 0.0, 1.0], cloud]))
    _, _, _, A_d = build_matrices(lam_diag, gamma=0.29)
    idx0 = int(np.argmin(np.abs(lam_diag)))
    diag0 = float((A_d[idx0] ** 2).sum())
    assert diag0 > 1.06, f"Expected > 1.06, got {diag0}"
    assert diag0 <= float(vzf.C0_Q)

    # 2. Refute false off-diagonal bound cR = 4.60 via 1D extremizer (Theorem 4):
    # As s -> 0, R(0, 0) reaches 4 * S_{29/100}(2) = 4 * 293/240 = 293/60 = 4.88333... > 4.60!
    assert float(Fraction(293, 60)) > 4.60
    assert float(Fraction(293, 60)) < float(vzf.CR_Q)

    # 3. Refute false off-diagonal bound cK = 3.30 via symmetric uniform lattice (s=1, L=100)
    lam_u = np.arange(-150, 151, dtype=float)
    _, M_u, K_u, A_u = build_matrices(lam_u, gamma=0.29)
    AAT_u = A_u @ A_u.T
    i, j = 100, 200  # separated by L = 100, rho = 1 => M_ij = K_ij
    ratio_u = float(AAT_u[i, j] / K_u[i, j])
    assert ratio_u > 3.30, f"Expected > 3.30, got {ratio_u}"
    assert ratio_u < float(vzf.CK_Q)


def test_theorem2_mellin_consistency_and_sign_negative_control():
    # Direct finite matrix on {-2, -1} union geometric grid on [0, infty)
    # compared against Mellin-Schur complement matrix M_2(mu) at mu = 4.0!
    K = 2
    mu = 4.0
    a = np.array([1.0, 2.0])
    # Discrete continuum approximation on [1e-5, 1e5] with log spacing
    N = 1000
    u = np.linspace(-11.0, 11.0, N)
    du = u[1] - u[0]
    x = np.exp(u)
    w_x = np.sqrt(x * du)

    # Direct Schur complement: H_aa + H_ac (mu I - H_cc)^{-1} H_ca
    H_cc = np.zeros((N, N), dtype=complex)
    for i in range(N):
        diff = x[i] - x
        diff[i] = np.inf
        H_cc[i, :] = 1j * w_x[i] * w_x / diff
    H_ac = np.zeros((K, N), dtype=complex)
    for k in range(K):
        H_ac[k, :] = 1j * w_x / (-a[k] - x)
    # H_ca = H_ac^H
    S_direct = H_ac @ np.linalg.solve(mu * np.eye(N) - H_cc, H_ac.conj().T)

    # Exact Mellin formula for C_K(mu) with CORRECT sign (+i (ln m - ln n) L)
    # vs WRONG flipped sign (-i (ln m - ln n) L)
    s_grid = np.linspace(1e-4, 24.0, 20000)
    ds = s_grid[1] - s_grid[0]
    L_grid = np.log(np.expm1(s_grid))
    wt = np.exp(-s_grid) / (mu - np.pi + 2.0 * np.pi * np.exp(-s_grid))
    phase_good = np.exp(1j * (np.log(a[0]) - np.log(a[1])) * L_grid / (2.0 * np.pi))
    phase_bad = np.conj(phase_good)
    c01_good = np.sum(wt * phase_good) * ds / np.sqrt(a[0] * a[1])
    c01_bad = np.sum(wt * phase_bad) * ds / np.sqrt(a[0] * a[1])

    # Correct sign matches direct matrix to < 0.002; flipped sign has OPPOSITE imaginary part!
    assert abs(S_direct[0, 1] - c01_good) < 0.005, f"Mismatch: {S_direct[0, 1]} vs {c01_good}"
    assert S_direct[0, 1].imag * c01_good.imag > 0.0
    assert S_direct[0, 1].imag * c01_bad.imag < 0.0
    assert abs(S_direct[0, 1] - c01_bad) > 0.04, "Negative control failed: flipped sign was not refuted!"


def test_theorem2_and_3_negative_controls_false_eigenvalues():
    certs = json.loads((REPO_ROOT / "verify" / "certificates.json").read_text(encoding="utf-8"))

    # Theorem 2 negative control: for K=10, mu=3.145 is STRICTLY ABOVE true eigenvalue (~3.14164)
    c10 = certs["thm2"][0]
    assert c10["K"] == 10
    z = np.array(c10["z_re"], dtype=float) + 1j * np.array(c10["z_im"], dtype=float)
    idx = np.arange(1, 11, dtype=float)
    H0 = np.zeros((10, 10), dtype=complex)
    for m in range(10):
        for n in range(10):
            if m != n:
                H0[m, n] = 1j / (n - m)
    mu_false = 3.145
    s_g = np.linspace(1e-4, 24.0, 8000)
    ds = s_g[1] - s_g[0]
    L_g = np.log(np.expm1(s_g))
    freqs = -np.log(idx) / (2.0 * np.pi)
    F = np.sum((z / np.sqrt(idx))[:, None] * np.exp(1j * freqs[:, None] * L_g[None, :]), axis=0)
    I_val = float(np.sum(np.abs(F) ** 2 * np.exp(-s_g) / (mu_false - np.pi + 2.0 * np.pi * np.exp(-s_g))) * ds)
    rq_false = float((np.real(np.vdot(z, H0 @ z)) + I_val) / np.vdot(z, z).real)
    assert rq_false < mu_false, "Negative control failed: inflated mu=3.145 was not refuted!"

    # Theorem 3 negative control: claiming lambda = 0.3510 is refuted (RQ < 0.3510)
    c3 = certs["thm3"]
    K = c3["K"]
    A = c3["A_num"] / c3["A_den"]
    B = c3["B_num"] / c3["B_den"]
    tau = np.array(c3["tau_int"], dtype=float) / c3["tau_scale"]
    u_g = np.linspace(1.0 - B, 1.0, 20001)
    D = np.zeros((K, K))
    G = np.zeros((K, K))
    for k in range(1, K + 1):
        for j in range(1, K + 1):
            D[k - 1, j - 1] = A * A / 3.0 if k == j else A * A / (np.sin(np.pi * (k - j) * A) ** 2)
            integrand = (A ** 3) / ((np.sin(np.pi * (u_g - k * A)) ** 2) * (np.sin(np.pi * (u_g - j * A)) ** 2))
            G[k - 1, j - 1] = float(np.trapezoid(integrand, u_g))
    lam_false = 0.3510
    rq_3_false = float((tau @ (D + G / (4.0 * (lam_false - 1.0 / 3.0))) @ tau) / (tau @ tau))
    assert rq_3_false < lam_false, "Negative control failed: inflated lambda=0.3510 was not refuted!"


def test_theorem4_phase_transition_and_negative_control():
    def S_g(g: Fraction, k: int) -> Fraction:
        return (1 - g) * sum((Fraction(1, j * j) for j in range(1, k + 1)), Fraction(0)) + Fraction(1, k + 1)

    g = Fraction(29, 100)
    assert S_g(g, 2) == Fraction(293, 240)
    assert S_g(g, 2) > S_g(g, 1) and S_g(g, 2) > S_g(g, 3)

    # Negative control: crossing gamma_2 = 1/3 shifts maximizer from k*=2 to k*=1
    g_above = Fraction(34, 100)
    assert S_g(g_above, 1) > S_g(g_above, 2)


def test_monotone_truncation_path_outer_sum():
    """Verify Lemma 2.3 (monotone truncation to [0,1]^3) across all 7 active sets."""
    rng = np.random.default_rng(20261214)

    def g_s(d, s):
        return d * w_gamma_np(d, 0.29) * w_gamma_np(s * d, 0.29)

    def f_out(x, a):
        return 1.0 / ((x ** 2) * ((1.0 + a * x) ** 2))

    def I_out(u, a):
        if a == 0.0:
            return 1.0 / u
        z = a * u
        return (1.0 / u) * (1.0 + z / (1.0 + z) - 2.0 * z * np.log(1.0 + 1.0 / z))

    def F_out(d1, d2, d3, a, s):
        X1 = max(1.0, d1)
        X2 = X1 + max(d1, d2)
        X3 = X2 + max(d2, d3)
        return (
            float(g_s(d1, s)) * f_out(X1, a)
            + float(g_s(d2, s)) * f_out(X2, a)
            + float(g_s(d3, s)) * f_out(X3, a)
            + I_out(X3 + 0.5 * d3, a)
        )

    # Test representative triples triggering every one of the 7 nonempty active sets S <= {1,2,3}
    samples = [
        (0.5, 0.4, 2.3), (0.5, 2.1, 0.4), (0.5, 2.1, 2.5),
        (2.2, 0.4, 0.5), (2.2, 2.4, 0.5), (2.2, 0.4, 2.5), (2.2, 2.5, 2.8),
    ]
    for _ in range(80):
        samples.append(tuple(rng.uniform(0.0, 5.0, size=3)))
    for s in (0.0, 0.25, 0.6, 1.0):
        for a in (0.0, 0.1, 0.3, 0.5):
            for d1, d2, d3 in samples:
                v_full = F_out(d1, d2, d3, a, s)
                v_trunc = F_out(min(d1, 1.0), min(d2, 1.0), min(d3, 1.0), a, s)
                assert v_full <= v_trunc + 1e-13, f"Truncation failed at {(d1, d2, d3, a, s)}: {v_full} > {v_trunc}"
