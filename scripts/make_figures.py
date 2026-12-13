#!/usr/bin/env python3
"""Generate 300 DPI publication-quality PDF figures for paper/main.tex."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "savefig.bbox": "tight",
})

OUT_DIR = Path(__file__).resolve().parent.parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    # Panel A: 52-year timeline of upper & lower bounds on C_1
    years_u = [1974, 1984, 2026]
    vals_u = [1.5 * np.pi, np.pi * np.sqrt(1 + (2 / 3) * np.sqrt(6 / 5)), 4.069]
    ax1.step(years_u, vals_u, where="post", color="#1f4e79", lw=2.0, label="Certified upper bound")
    ax1.scatter(years_u, vals_u, color="#1f4e79", zorder=5, s=36)
    ax1.annotate("MV (1974)\n$3\\pi/2 \\approx 4.712$", (1974, vals_u[0]), xytext=(1976, 4.78), fontsize=8)
    ax1.annotate("Preissmann (1984)\n$4.1325$", (1984, vals_u[1]), xytext=(1986, 4.28), fontsize=8)
    ax1.annotate("Theorem 1 (2026)\n$< 4.069$", (2026, vals_u[2]), xytext=(2005, 3.82),
                 arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=0.9), fontsize=8.5, fontweight="bold", color="#1f4e79")

    ax1.axhline(np.pi, color="#8b2635", ls="--", lw=1.2, label="Schur baseline $\\pi \\approx 3.14159$")
    ax1.scatter([2026], [3.14248], color="#c0392b", marker="^", s=50, zorder=6, label="Theorem 2 ($> 3.14248$)")
    ax1.fill_between([2023, 2028], [3.14248, 3.14248], [4.069, 4.069], color="#dce8f2", alpha=0.55)
    ax1.set_xlim(1971, 2030)
    ax1.set_ylim(3.02, 4.98)
    ax1.set_xlabel("Year")
    ax1.set_ylabel("Constant $\\overline{C}_1$")
    ax1.set_title("(a) 52-year progression of bounds on $\\overline{C}_1$")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.9)

    # Panel B: Yangjit parametric family C(alpha)
    a_left = np.linspace(0.5, 1.0, 200)
    a_right = np.linspace(1.0, 1.5, 200)
    a_all = np.concatenate([a_left, a_right])
    Kmax = np.pi ** 2 / 3.0
    U_old = Kmax * (1.0 + np.sqrt(6.0 / 5.0))
    U_new = 6.632

    def env(a, U0):
        t = 2.0 * np.abs(a - 1.0)
        return (U0 ** t) * (Kmax ** (1.0 - t))

    y_old = env(a_all, U_old)
    y_new = env(a_all, U_new)
    ax2.plot(a_all, y_old, color="#7f8c8d", ls="--", lw=1.8, label="Preissmann (1984) + Yangjit (2023)")
    ax2.plot(a_all, y_new, color="#1f4e79", lw=2.1, label="Theorem 1 + Corollary 1.2 (2026)")
    ax2.fill_between(a_all, y_new, y_old, color="#a9cce3", alpha=0.45, label="Strict improvement region")
    ax2.scatter([1.0], [Kmax], color="#2c3e50", s=40, zorder=5, label="Exact $\\overline{C}(1) = \\pi^2/3$")
    ax2.scatter([0.5, 1.5], [0.350564 * np.pi ** 2] * 2, color="#c0392b", marker="^", s=45, zorder=5,
                label="Theorem 3 lower bound ($> 3.4599$)")
    ax2.set_xlim(0.47, 1.53)
    ax2.set_ylim(3.0, 7.2)
    ax2.set_xlabel("Exponent $\\alpha$")
    ax2.set_ylabel("Parametric constant $\\overline{C}(\\alpha)$")
    ax2.set_title("(b) Parametric family $\\overline{C}(\\alpha)$ on $[1/2, 3/2]$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.9, fontsize=7.8)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig1_timeline_records.pdf")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    # Panel A: Lemma B certified curve B(r) vs tightest R(r^2, 0) across r = sqrt(s) in [0, 1]
    g = 0.29
    r_grid = np.linspace(0.0, 1.0, 101)
    s_grid = r_grid ** 2
    k_s = 2.0 * r_grid / (1.0 + s_grid)
    B_cert = 4.18 * k_s + 5.20 * (1.0 - k_s)

    def w(x):
        return np.where(x >= 1.0, 1.0 - g, 1.0 - 2 * g * np.sqrt(np.maximum(x, 0.0)) + g * x)

    # Exact 1D extremizer lower envelope of R(s, 0): 2/(1+s) * 2*S_s + 2s/(1+s) * 2*S_1
    R_ext = []
    for s in s_grid:
        # 2-atom + continuum at s
        s_a = max(
            (1 - g) * w(s) * sum(1.0 / j ** 2 for j in range(1, k + 1)) + 1.0 / (k + 1)
            for k in range(0, 6)
        )
        s_1 = max(
            (1 - g) * (1 - g) * sum(1.0 / j ** 2 for j in range(1, k + 1)) + 1.0 / (k + 1)
            for k in range(0, 6)
        )
        R_ext.append((4.0 / (1.0 + s)) * s_a + (4.0 * s / (1.0 + s)) * s_1)
    R_ext = np.array(R_ext)

    ax1.plot(r_grid, B_cert, color="#1f4e79", lw=2.2, label="Certified upper curve $\\mathcal{B}(r) = 4.18\\,k + 5.20\\,(1-k)$")
    ax1.plot(r_grid, R_ext, color="#c0392b", lw=1.8, ls="--", label="1D extremizer family $R_{\\mathrm{ext}}(r^2, 0)$")
    ax1.fill_between(r_grid, R_ext, B_cert, color="#d6eaf8", alpha=0.5, label="Rigorous safety margin")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(3.85, 5.32)
    ax1.set_xlabel("$r = \\sqrt{s} = \\sqrt{\\delta_\\ell / \\delta_m}$")
    ax1.set_ylabel("Off-diagonal ratio $R(s, \\tau)$")
    ax1.set_title("(a) Lemma B envelope vs. 1D extremizer ($\\gamma = 29/100$)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.9, fontsize=8.0)

    # Panel B: Theorem 4 exact 1D phase transitions S_gamma(k)
    g_arr = np.linspace(0.15, 0.50, 200)
    colors = ["#7f8c8d", "#2980b9", "#c0392b", "#27ae60", "#8e44ad"]
    for k, col in zip(range(5), colors):
        h_k = sum(1.0 / (j * j) for j in range(1, k + 1))
        y = (1.0 - g_arr) * h_k + 1.0 / (k + 1)
        lw = 2.4 if k == 2 else 1.4
        ax2.plot(g_arr, y, color=col, lw=lw, label=f"$k = {k}$")
    for k_c in (1, 2, 3, 4):
        gc = 1.0 / (k_c + 1)
        if 0.15 <= gc <= 0.50:
            ax2.axvline(gc, color="#95a5a6", ls=":", lw=1.0)
    ax2.axvline(0.29, color="#c0392b", ls="--", lw=1.2)
    ax2.scatter([0.29], [293 / 240], color="#c0392b", s=55, zorder=6)
    ax2.annotate("$\\gamma = 29/100$\n$k^*=2,\\; S = 293/240$", (0.29, 293 / 240),
                 xytext=(0.33, 1.29), arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.0),
                 fontsize=8.3, fontweight="bold", color="#c0392b")
    ax2.set_xlim(0.15, 0.50)
    ax2.set_ylim(0.95, 1.42)
    ax2.set_xlabel("Splitting parameter $\\gamma$")
    ax2.set_ylabel("Functional $S_\\gamma(k)$")
    ax2.set_title("(b) Exact 1D phase transitions at $\\gamma_k = 1/(k+1)$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.9, ncol=2, fontsize=8.0)

    fig.tight_layout(w_pad=2.2)
    fig.savefig(OUT_DIR / "fig2_kernel_phase.pdf")
    plt.close(fig)


def make_fig3():
    fig, ax = plt.subplots(figsize=(6.4, 3.8))

    # Empirical & FLINT-Arb certified spectral excess mu_K - pi vs K
    K_cert = np.array([10, 50, 200, 500])
    exc_cert = np.array([3.141639, 3.141920, 3.142280, 3.142480]) - np.pi
    exc_rq = np.array([3.143444633, 3.142068444, 3.142452541, 3.142509040]) - np.pi

    # Rodgers (2026) K = 1 exact excess
    ax.scatter([1], [1.681e-8], color="#7f8c8d", marker="s", s=65, zorder=6,
               label="Rodgers (Aug 2026, $K = 1$): $1.681 \\times 10^{-8}$")
    ax.plot(K_cert, exc_cert, color="#1f4e79", lw=2.0, marker="o", ms=6.5, zorder=5,
            label="Theorem 2 FLINT-Arb certified lower bounds")
    ax.scatter(K_cert, exc_rq, color="#c0392b", marker="^", s=45, zorder=6,
               label="Certified Rayleigh quotients (55-digit check)")

    # Reference scaling guide
    k_line = np.geomspace(10, 500, 100)
    ax.plot(k_line, 2.5e-5 * (k_line / 10.0) ** 0.90, color="#95a5a6", ls=":", lw=1.2,
            label="Visual guide $\\propto K^{0.90}$")

    ax.annotate("Rodgers (2026)\n$1.681 \\times 10^{-8}$", (1, 1.681e-8), xytext=(2.2, 3.5e-8),
                arrowprops=dict(arrowstyle="->", color="#7f8c8d", lw=0.9), fontsize=8.3)
    ax.annotate("$K = 500$: $> 8.87 \\times 10^{-4}$\n($> 52{,}780\\times$ Rodgers)",
                (500, exc_cert[-1]), xytext=(48, 1.8e-3),
                arrowprops=dict(arrowstyle="->", color="#1f4e79", lw=1.0),
                fontsize=8.5, fontweight="bold", color="#1f4e79")

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.7, 900)
    ax.set_ylim(5e-9, 8e-3)
    ax.set_xlabel("Number of coupled half-lattice atoms $K$")
    ax.set_ylabel("Spectral excess $\\mu_K - \\pi$")
    ax.set_title("Multi-atom Mellin-Toeplitz lower bounds on $\\overline{C}_1 - \\pi$")
    ax.grid(True, which="both", ls=":", alpha=0.4)
    ax.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.0)

    fig.tight_layout()
    fig.savefig(OUT_DIR / "fig3_mellin_scaling.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("FIGURES_OK:", sorted(p.name for p in OUT_DIR.glob("*.pdf")))
