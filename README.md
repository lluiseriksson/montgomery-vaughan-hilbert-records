# Strict Two-Sided Improvements for the Montgomery-Vaughan Weighted Hilbert Inequality

Complete proofs, zero-float interval certificates, 55-digit high-precision checks, adversarial tests, and a constructive Lean 4.36.0 formalization of the algebraic reductions and rational comparisons accompanying the paper *"Strict Two-Sided Improvements for the Montgomery-Vaughan Weighted Hilbert Inequality"*.

## Main Certified Results

| Quantity | Previous Bound | This Work | Improvement |
| :--- | :--- | :--- | :--- |
| $\overline{C}(1/2)$ upper | $6.893738$ (Preissmann 1984) | $< 6.632$ (Theorem 1) | $-0.2617$ ($-3.80\%$) |
| $\overline{C}_1$ upper | $4.132474$ (Preissmann 1984) | $< 4.069$ (Theorem 1) | $-0.0635$ ($-1.54\%$) |
| $\overline{C}_1 - \pi$ lower | $1.681 \times 10^{-8}$ (Rodgers 2026) | $> 8.873 \times 10^{-4}$ (Theorem 2) | $> 52{,}780\times$ larger |
| $\overline{C}(1/2)/\pi^2$ lower | $0.35047$ (Yangjit 2023) | $> 0.350564$ (Theorem 3) | $+9.4 \times 10^{-5}$ |
| Quadratic barrier | $3.19497$ (Yangjit 2023) | $> 3.195265$ (Theorem 3) | $+2.95 \times 10^{-4}$ |
| 1D lower bound on $c_R$ at $\gamma = 29/100$ | N/A | $S_{29/100}(2) = 293/240$, $c_R \ge 293/60$ (Theorem 4) | Exact phase transitions $\gamma_k = 1/(k+1)$ |

## Independent Verification Layers

1. **Zero-float AST-(0,0,0) FLINT-Arb verifier:**
   ```bash
   python verify/verify_zero_float.py
   ```
2. **Independent 55-digit `mpmath` check:**
   ```bash
   python verify/hp_check.py
   ```
3. **Adversarial & negative-control `pytest` suite:**
   ```bash
   pytest -v -W error tests/test_adversarial.py
   ```
4. **Constructive Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$):**
   ```bash
   cd lean && lake build
   ```
5. **Manuscript:** `paper/main.tex` and `paper/main.pdf` (compiled with zero warnings, zero overfull/underfull boxes).

## License

MIT License (see `LICENSE`).
