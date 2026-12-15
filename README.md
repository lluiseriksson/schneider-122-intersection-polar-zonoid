# Generic Intersection Bodies Are Not Polar Zonoids in Dimensions n >= 3: Resolution of Schneider's Problem 1.22

Author: Lluis Eriksson

## Overview

This repository accompanies the manuscript proving that for every dimension $n \ge 3$, the set
$\mathcal{U}_n = \{K \in \mathcal{K}_s^n : IK \notin \mathcal{Z}^\circ_n\}$ of origin-symmetric convex bodies whose intersection body is not the polar of a zonoid is **open and dense** in $(\mathcal{K}_s^n, d_H)$, completely resolving Rolf Schneider's Problem 1.22 (AIM *Fourier Analytic Methods in Convex Geometry*) in every dimension $n \ge 3$ and establishing the sharp dimensional threshold against $n = 2$ (where $\mathcal{Z}^\circ_2 = \mathcal{K}_s^2$).

Main results verified and formalized in this repository:
- **Theorem 1.1:** Complete resolution and topological strengthening (open and dense $\mathcal{U}_n$ for all $n \ge 3$, versus $\mathcal{U}_2 = \emptyset$).
- **Theorem 1.2:** Explicit flat-cap ellipsoid obstructions in all dimensions $n \ge 3$ (universal flat-cap limit $-(n - 2)$), exact all-depth obstruction for $B_{2,\delta}^4$ ($\delta \in (0, 1)$), exact polynomial threshold $h_* = \sqrt{(5 - 2\sqrt{5})/3}$ for $B_{2,\delta}^6$, and a short geometric proof that $I(B_\infty^3) \notin \mathcal{Z}^\circ_3$ (ratio $9/8 \neq 1$).
- **Theorem 1.3:** Nonlocal Bochner and Hecke blow-up for arbitrary smooth strictly convex non-ellipsoids via exact gnomonic intertwining, explicit nonnegative-cosine dual witnesses $\psi_\sigma$, truncated non-elliptical cone perturbations at scale $\tau = \alpha^{1 + 1/n}$, and one-dimensional $H^{n/2}$ Fourier-algebra remainder bounds.

## Verification layers

1. **Zero-float exact rational verification** (`verify/verify_zero_float.py`, AST purity `(0, 0, 0)`):
   ```bash
   python3 verify/verify_zero_float.py
   ```
2. **50-digit arbitrary-precision verification** (`verify/hp_check.py`, `mpmath`):
   ```bash
   python3 verify/hp_check.py
   ```
3. **Adversarial test suite** (`tests/test_schneider_122.py`):
   ```bash
   pytest -W error
   ```
4. **Lean 4.36.0 Init-only formalization** (`lean/Schneider122/Core.lean`, `-DwarningAsError=true`, axioms within `{propext, Quot.sound}`):
   ```bash
   cd lean && lake build && lake env lean -DwarningAsError=true AuditAxioms.lean
   ```

## License

MIT License (see `LICENSE`).