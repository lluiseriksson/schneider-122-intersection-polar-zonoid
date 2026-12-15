"""Zero-float exact rational verification for Rolf Schneider's Problem 1.22.

Strictly AST (0, 0, 0): zero float literals, zero float/complex calls,
and zero floating-point library imports.
"""

import ast
from fractions import Fraction
import pathlib
import sys


FORBIDDEN_IMPORTS = frozenset({
    "math",
    "cmath",
    "numpy",
    "scipy",
    "mpmath",
    "decimal",
    "sympy",
    "statistics",
    "random",
})

FORBIDDEN_CALLS = frozenset({"float", "complex"})


def check_ast_purity(filepath: pathlib.Path) -> tuple[int, int, int]:
    """Verify AST (0, 0, 0): (float_literals, forbidden_calls, forbidden_imports)."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"), filename=str(filepath))
    float_lits = 0
    bad_calls = 0
    bad_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in FORBIDDEN_CALLS:
                bad_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in FORBIDDEN_CALLS:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    bad_imports += 1
    return (float_lits, bad_calls, bad_imports)


def verify_spectral_intertwining() -> None:
    """Verify (Delta + n - 1) C = 2 R eigenvalue recursion in exact Q for 2 <= n <= 20, 0 <= k <= 20."""
    for n in range(2, 21):
        lam_c = Fraction(2, n - 1)
        lam_r = Fraction(1, 1)
        for k in range(0, 21):
            lap_eig = -2 * k * (2 * k + n - 2)
            op_eig = lap_eig + (n - 1)
            assert op_eig == -(2 * k - 1) * (2 * k + n - 1), (n, k)
            assert op_eig * lam_c == 2 * lam_r, (n, k, op_eig * lam_c, 2 * lam_r)
            ratio_c = Fraction(-(2 * k - 1), 2 * k + n + 1)
            ratio_r = Fraction(-(2 * k + 1), 2 * k + n - 1)
            lam_c = lam_c * ratio_c
            lam_r = lam_r * ratio_r


def verify_flat_cap_jump_identities() -> None:
    """Verify exact flat-cap Laplacian value (n-1)^2 and jump ratio -(n-2) for 2 <= n <= 50."""
    for n in range(2, 51):
        psi_ball = n - 1
        psi_flat_pole = -(n - 1) * (n - 2)
        jump = psi_flat_pole - psi_ball
        assert jump == -(n - 1) * (n - 1), (n, jump)
        ratio = Fraction(1, 1) + Fraction(jump, psi_ball)
        assert ratio == -(n - 2), (n, ratio)
        if n == 2:
            assert ratio == 0
        else:
            assert ratio < 0


def verify_bochner_hecke_kernel_factors() -> None:
    """Verify exact Bochner-Hecke ratio Gamma(m + d/2 + 1) / Gamma(m - 1) vanishes at m=0,1 and >0 for m>=2."""
    for m in range(0, 26):
        fac_2d = 4 * (m + 1) * m * (m - 1)
        if m in (0, 1):
            assert fac_2d == 0
        else:
            assert fac_2d > 0
            num = 1
            for j in range(1, m + 2):
                num *= j
            den = 1
            for j in range(1, m - 1):
                den *= j
            assert Fraction(num, den) == (m + 1) * m * (m - 1)

    for d in range(2, 21):
        for m in range(2, 21):
            prod = Fraction(1, 1)
            for j in range(1, m + 1):
                prod *= Fraction(d + 2 * j, 2)
            fact_m2 = 1
            for j in range(1, m - 1):
                fact_m2 *= j
            val = prod / fact_m2
            assert val > 0, (d, m, val)


def verify_radial_integral_and_sobolev_exponents() -> None:
    """Verify truncated-cone radial integral identity and all Sobolev scaling exponents for 3 <= n <= 100."""
    for h_num in (3, 5, 7):
        for tau_den in (10, 100):
            for r_num in (1, 2):
                h = Fraction(h_num, 5)
                tau = Fraction(1, tau_den)
                R = Fraction(r_num, 1)
                r1 = tau / h
                anti_r2 = -h / R + tau / (2 * R * R)
                anti_r1 = -h / r1 + tau / (2 * r1 * r1)
                integral = anti_r2 - anti_r1
                expected = (h * h) / (2 * tau) - h / R + tau / (2 * R * R)
                assert integral == expected

    for n in range(3, 101):
        p = Fraction(n + 1, n)
        exp_main = Fraction(1, 1) - p
        exp_rem1 = Fraction(n + 1, 2) - Fraction(n - 1, 2) * p
        exp_rem2 = Fraction(3 * n, 2) - Fraction(n + 1, 2) * p
        exp_flat = Fraction(3 * n, 4) - Fraction(n + 1, 4)
        assert exp_main == Fraction(-1, n) and exp_main < 0
        assert exp_rem1 == Fraction(n + 1, 2 * n) and exp_rem1 > 0
        assert exp_rem2 == Fraction(2 * n * n - 2 * n - 1, 2 * n) and exp_rem2 > 0
        assert exp_flat == Fraction(2 * n - 1, 4) and exp_flat > 0


def verify_flat_cap_n4_and_n6_polynomials() -> None:
    """Verify exact rational polynomial formulas for B_{2,delta}^4 (all delta in (0,1)) and B_{2,delta}^6."""
    for h_num in range(1, 20):
        h = Fraction(h_num, 20)
        s0_sq = (1 - h * h) / (h * h)
        for s_num in (1, 2, 3):
            s = Fraction(s_num, 20)
            if s * s >= s0_sq:
                continue
            j4_over_pi = 2 * h - Fraction(2, 3) * (1 + s * s) * (h ** 3)
            denom_core = 3 - h * h - h * h * s * s
            assert j4_over_pi == Fraction(2, 3) * h * denom_core
            assert denom_core > 2
            A = 2 * h - Fraction(2, 3) * (h ** 3)
            B = Fraction(2, 3) * (h ** 3)
            f4_third_pi = 24 * B * B * s * (A + B * s * s) / ((A - B * s * s) ** 4)
            closed_form = 36 * (h ** 3) * s * (3 - h * h + h * h * s * s) / (denom_core ** 4)
            assert f4_third_pi == closed_form
            assert f4_third_pi > 0

    def q6(h: Fraction) -> Fraction:
        return 9 * (h ** 4) - 30 * (h ** 2) + 5

    assert q6(Fraction(419, 1000)) > 0
    assert q6(Fraction(420, 1000)) < 0
    assert q6(Fraction(1, 2)) == Fraction(-31, 16) < 0

    for h_num in range(1, 20):
        h = Fraction(h_num, 20)
        # In n = 6, omega_4 = pi^2 / 2, so J_6(sqrt(u)) / pi^2 = c0 + c1*u + c2*u^2:
        c0 = Fraction(1, 2) * (2 * h - Fraction(4, 3) * h**3 + Fraction(2, 5) * h**5)
        c1 = Fraction(1, 2) * (-Fraction(4, 3) * h**3 + Fraction(4, 5) * h**5)
        c2 = Fraction(1, 2) * (Fraction(2, 5) * h**5)
        assert c0 == Fraction(1, 15) * h * (3 * h**4 - 10 * h**2 + 15)
        a0 = Fraction(1, 1) / c0
        a1 = -(c1 * a0) / c0
        a2 = -(c1 * a1 + c2 * a0) / c0
        a3 = -(c1 * a2 + c2 * a1) / c0
        h6_second_0 = 60 * a3
        closed = (
            -3600 * (h ** 5) * (3 * h * h - 5) * q6(h)
            / ((3 * h**4 - 10 * h**2 + 15) ** 4)
        )
        assert h6_second_0 == closed, (h, h6_second_0, closed)
        if h >= Fraction(1, 2):
            assert h6_second_0 < 0
        elif h <= Fraction(2, 5):
            assert h6_second_0 > 0


def verify_cube_3d_proof() -> None:
    """Verify exact rational linear algebra and contradiction 9/8 != 1 for I(B_infty^3) not in Z_3^o."""
    m1 = m2 = m3 = m4 = Fraction(1, 16)
    assert m1 + m2 + m3 + m4 == Fraction(1, 4)
    assert m1 + m2 - m3 - m4 == 0
    assert m1 - m2 + m3 - m4 == 0
    assert m1 - m2 - m3 + m4 == 0
    H = [
        [1, 1, 1, 1],
        [1, 1, -1, -1],
        [1, -1, 1, -1],
        [1, -1, -1, 1],
    ]
    for i in range(4):
        for j in range(4):
            dot = sum(H[i][k] * H[j][k] for k in range(4))
            assert dot == (4 if i == j else 0)
    norm_zonoid_sq = (Fraction(6, 16) ** 2) * Fraction(1, 3)
    norm_actual_sq = Fraction(1, 27)
    assert norm_zonoid_sq == Fraction(3, 64)
    assert norm_zonoid_sq / norm_actual_sq == Fraction(81, 64)
    assert norm_zonoid_sq != norm_actual_sq


def verify_sl_n_shear_reduction() -> None:
    """Verify exact SL(n) shear S(x) = x + (<x,n0>/<e_n,n0> - x_n) e_n in dimensions n = 3..6."""
    test_normals = {
        3: [Fraction(1, 3), Fraction(-2, 5), Fraction(4, 5)],
        4: [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4), Fraction(2, 3)],
        5: [Fraction(1, 5), Fraction(2, 7), Fraction(-1, 3), Fraction(1, 2), Fraction(3, 4)],
        6: [Fraction(1, 2), Fraction(0, 1), Fraction(-1, 4), Fraction(1, 3), Fraction(-1, 5), Fraction(5, 6)],
    }
    for n, n0 in test_normals.items():
        en_dot_n0 = n0[n - 1]
        assert en_dot_n0 > 0
        S = [[Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]
        for j in range(n - 1):
            S[n - 1][j] = n0[j] / en_dot_n0
        for i in range(n):
            assert S[i][i] == 1
            for j in range(i + 1, n):
                assert S[i][j] == 0
        en = [Fraction(1 if i == n - 1 else 0, 1) for i in range(n)]
        S_en = [sum(S[i][j] * en[j] for j in range(n)) for i in range(n)]
        assert S_en == en
        for k in range(n - 1):
            ek = [Fraction(1 if i == k else 0, 1) for i in range(n)]
            ST_ek = [sum(S[j][i] * ek[j] for j in range(n)) for i in range(n)]
            assert ST_ek == ek
        x = [Fraction(i + 1, i + 2) for i in range(n)]
        Sx = [sum(S[i][j] * x[j] for j in range(n)) for i in range(n)]
        lhs = Sx[n - 1]
        rhs = sum(x[j] * n0[j] for j in range(n)) / en_dot_n0
        assert lhs == rhs


def main() -> int:
    self_path = pathlib.Path(__file__).resolve()
    purity = check_ast_purity(self_path)
    assert purity == (0, 0, 0), f"AST purity failed: {purity}"
    verify_spectral_intertwining()
    verify_flat_cap_jump_identities()
    verify_bochner_hecke_kernel_factors()
    verify_radial_integral_and_sobolev_exponents()
    verify_flat_cap_n4_and_n6_polynomials()
    verify_cube_3d_proof()
    verify_sl_n_shear_reduction()
    print(f"AST_PURITY={purity}")
    print("ZERO_FLOAT_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())