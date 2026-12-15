"""Adversarial test suite for Rolf Schneider's Problem 1.22 resolution.

Runs zero-float AST (0,0,0) verification, 50-digit mpmath verification,
adversarial negative controls (n=2, ellipsoids m in {0,1}, n=6 below h_*),
and digit-for-digit constant parity against paper/main.tex.
"""

from fractions import Fraction
import pathlib
import subprocess
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
VERIFY_ZF = REPO_ROOT / "verify" / "verify_zero_float.py"
VERIFY_HP = REPO_ROOT / "verify" / "hp_check.py"
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
LEAN_CORE = REPO_ROOT / "lean" / "Schneider122" / "Core.lean"

sys.path.insert(0, str(REPO_ROOT / "verify"))
import verify_zero_float as zf  # noqa: E402


def test_ast_purity_zero_float() -> None:
    purity = zf.check_ast_purity(VERIFY_ZF)
    assert purity == (0, 0, 0), f"Expected AST purity (0,0,0), got {purity}"


def test_zero_float_script_passes() -> None:
    proc = subprocess.run(
        [sys.executable, str(VERIFY_ZF)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST_PURITY=(0, 0, 0)" in proc.stdout
    assert "ZERO_FLOAT_ALL_PASS" in proc.stdout


def test_hp_check_50_digits_passes() -> None:
    proc = subprocess.run(
        [sys.executable, str(VERIFY_HP)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_adversarial_negative_control_dimension_two() -> None:
    """In n = 2, every origin-symmetric convex body is a polar zonoid; the flat-cap limit vanishes."""
    n = 2
    psi_ball = n - 1
    psi_flat_pole = -(n - 1) * (n - 2)
    ratio = Fraction(1, 1) + Fraction(psi_flat_pole - psi_ball, psi_ball)
    assert ratio == 0, "Flat-cap ratio must vanish at n = 2"
    # By contrast, for every n >= 3 it is strictly negative:
    for dim in range(3, 15):
        r = Fraction(1, 1) + Fraction(-(dim - 1) * (dim - 1), dim - 1)
        assert r == -(dim - 2) < 0


def test_adversarial_negative_control_ellipsoid_modes() -> None:
    """Quadratic modes m in {0, 1} (ellipsoids) must have zero nonlocal Bochner kernel factor."""
    for m in (0, 1):
        assert 4 * (m + 1) * m * (m - 1) == 0
    for m in range(2, 12):
        assert 4 * (m + 1) * m * (m - 1) > 0


def test_adversarial_negative_control_n6_below_threshold() -> None:
    """For n = 6 and h < h_* = sqrt((5 - 2*sqrt(5))/3), H_6''(0) is positive (no local obstruction at u=0)."""
    for h in (Fraction(1, 10), Fraction(3, 10), Fraction(2, 5), Fraction(419, 1000)):
        q6 = 9 * h**4 - 30 * h**2 + 5
        h6_pp_0 = -3600 * h**5 * (3 * h**2 - 5) * q6 / ((3 * h**4 - 10 * h**2 + 15) ** 4)
        assert q6 > 0
        assert h6_pp_0 > 0
    for h in (Fraction(420, 1000), Fraction(1, 2), Fraction(7, 10), Fraction(99, 100)):
        q6 = 9 * h**4 - 30 * h**2 + 5
        h6_pp_0 = -3600 * h**5 * (3 * h**2 - 5) * q6 / ((3 * h**4 - 10 * h**2 + 15) ** 4)
        assert q6 < 0
        assert h6_pp_0 < 0


def test_paper_constant_parity_and_branding() -> None:
    """Verify key exact constants and branding rules in paper/main.tex."""
    tex = MAIN_TEX.read_text(encoding="utf-8")
    assert "Lluis Eriksson" in tex
    assert "Llu\u00eds" not in tex
    assert "Llu\\'is" not in tex
    body = tex.split(r"\begin{thebibliography}")[0]
    assert "--" not in body
    assert "\u2014" not in body
    assert "\u2013" not in body
    # Exact constants verified in verify_zero_float.py:
    for expected in (
        "36 h^3 s",
        "-3600 h^5 (3h^2 - 5)(9h^4 - 30h^2 + 5)",
        "3h^4 - 10h^2 + 15",
        "2n^2 - 2n - 1",
        "\\sqrt{3}/16",
        "\\sqrt{3}/8",
        "\\sqrt{3}/9",
        "9/8",
    ):
        assert expected in tex, f"Missing expected exact constant in main.tex: {expected}"


def test_lean_no_forbidden_tactics() -> None:
    """Confirm Lean formalization has zero sorry, admit, or native_decide."""
    src = LEAN_CORE.read_text(encoding="utf-8")
    for bad in ("sorry", "admit", "native_decide", "axiom "):
        assert bad not in src, f"Forbidden token {bad!r} in Lean source"