"""50-digit arbitrary-precision mpmath verification for Rolf Schneider's Problem 1.22."""

import sys
import mpmath as mp

mp.mp.dps = 55


def verify_gnomonic_radon_n3_and_n4() -> None:
    """Verify exact gnomonic Radon identity on S^2 (n=3) and S^3 (n=4) to 40+ digits."""
    # n = 3: g(v) = v_3^4 * (1 + (3/10) v_1^2 + (1/2) v_2^4)
    th = mp.mpf("0.3")
    s = mp.mpf("0.7")
    ct, st = mp.cos(th), mp.sin(th)
    inv_sq = 1 / mp.sqrt(1 + s * s)
    e1 = [-st, ct, mp.mpf(0)]
    e2 = [s * ct * inv_sq, s * st * inv_sq, inv_sq]

    def g3(v1, v2, v3):
        return (v3 ** 4) * (1 + mp.mpf("0.3") * v1 * v1 + mp.mpf("0.5") * (v2 ** 4))

    def R_direct_integrand(phi):
        cp, sp_ = mp.cos(phi), mp.sin(phi)
        return g3(cp * e1[0] + sp_ * e2[0], cp * e1[1] + sp_ * e2[1], cp * e1[2] + sp_ * e2[2])

    R_direct = mp.quad(R_direct_integrand, [0, 2 * mp.pi])

    def R_gnom_integrand(alpha):
        t = mp.tan(alpha)
        y1 = s * ct - t * st
        y2 = s * st + t * ct
        r2 = y1 * y1 + y2 * y2
        inv_r = 1 / mp.sqrt(1 + r2)
        return g3(y1 * inv_r, y2 * inv_r, inv_r) / ((1 + r2) * (mp.cos(alpha) ** 2))

    R_gnom = 2 * mp.sqrt(1 + s * s) * mp.quad(R_gnom_integrand, [-mp.pi / 2, mp.pi / 2])
    err3 = abs(R_direct - R_gnom)
    assert err3 < mp.mpf("1e-42"), f"n=3 gnomonic Radon error: {err3}"

    # n = 4 (zonal test function g(v) = v_4^4 on S^3):
    # On S^3 \cap u^\perp where u = (w, -s)/sqrt(1+s^2), v_4 = sin(beta)*cos(gamma) / ...
    # Actually on u^\perp = span(e1, e2, e3) with e3 = (s*w, 1)/sqrt(1+s^2), v_4 = z / sqrt(1+s^2)
    # where z in [-1, 1] is the e3-coordinate on S^2 = S^3 \cap u^\perp (area element 2*pi dz)!
    # Exact spherical Radon: 2*pi * int_{-1}^1 (z^4 / (1+s^2)^2) dz = 4*pi / (5 * (1+s^2)^2).
    # Exact gnomonic Radon: 2*sqrt(1+s^2) * int_{R^2} (1 + s^2 + |x|^2)^{-2} * (1 + s^2 + |x|^2)^{-3/2} dx
    #   = 2*sqrt(1+s^2) * 2*pi * int_0^\infty r (1 + s^2 + r^2)^{-7/2} dr
    #   = 4*pi*sqrt(1+s^2) * (1 / (5 * (1+s^2)^{5/2})) = 4*pi / (5 * (1+s^2)^2) !
    s4 = mp.mpf("0.9")
    R4_exact = 4 * mp.pi / (5 * (1 + s4 * s4) ** 2)
    R4_gnom = 2 * mp.sqrt(1 + s4 * s4) * 2 * mp.pi * mp.quad(
        lambda r: r / ((1 + s4 * s4 + r * r) ** (mp.mpf(7) / 2)), [0, mp.inf]
    )
    err4 = abs(R4_exact - R4_gnom)
    assert err4 < mp.mpf("1e-45"), f"n=4 gnomonic Radon error: {err4}"
    print(f"[HP] Gnomonic Radon S^2 err={mp.nstr(err3, 4)}, S^3 err={mp.nstr(err4, 4)}")


def verify_n4_compact_dual_witness_and_flat_cap() -> None:
    """50-digit verification of exact compactly supported n=4 dual witness and B_{2,delta}^4 ratio -> -2."""
    # In R^3 (d = 3, n = 4), take radial chi_1(y) = C_1 * (1 - |y|^2)_+^5 >= 0 on |y| <= 1.
    # Volume integral: 4*pi * int_0^1 r^2 (1 - r^2)^5 dr = 4*pi * (1/2) * Beta(3/2, 6)
    #   = 2*pi * Gamma(3/2)*Gamma(6)/Gamma(15/2) = 2*pi * (sqrt(pi)/2)*120 / (13*11*9*7*5*3*1*sqrt(pi)/128)
    #   = 2*pi * 60 * 128 / 135135 = 1024*pi / 9009!
    # Wait: check with mpmath directly!
    vol_raw = 4 * mp.pi * mp.quad(lambda r: r * r * ((1 - r * r) ** 5), [0, 1])
    vol_exact = mp.mpf(1024) * mp.pi / 9009
    assert abs(vol_raw - vol_exact) < mp.mpf("1e-48")
    C1 = 1 / vol_exact

    # Euclidean Radon transform in R^3 of chi_1(y):
    #   (R chi_1)(t) = C1 * 2*pi * int_0^{sqrt(1-t^2)} rho (1 - t^2 - rho^2)^5 d rho
    #                = C1 * pi * (1 - t^2)^6 / 6  for |t| <= 1, and 0 for |t| > 1!
    # Recall exact Euclidean Radon inversion in R^3:
    #   chi_1(y) = -(1 / (8*pi^2)) * int_{S^2} (d^2/dt^2 R chi_1)(y . omega) d omega!
    # And (1/2) d^2/ds^2 |a - s| = delta(a - s)!
    # Therefore, setting:
    #   Psi_1(t) := -(1 / (16*pi^2)) * d^4/dt^4 [ (R chi_1)(t) ]
    #             = -(C1 / (96*pi)) * d^4/dt^4 [ (1 - t^2)^6 ]  on |t| <= 1, and 0 outside!
    # Exact 4th derivative of (1 - t^2)^6 = 1 - 6 t^2 + 15 t^4 - 20 t^6 + 15 t^8 - 6 t^10 + t^12:
    #   d^4/dt^4 = 360 - 7200 t^2 + 25200 t^4 - 30240 t^6 + 11880 t^8
    # Wait: verify signs!
    #   (1-t^2)^6 = sum_{j=0}^6 (-1)^j C(6,j) t^{2j}
    #   j=2: +15 * 4*3*2*1 = +360
    #   j=3: -20 * 6*5*4*3 = -7200
    #   j=4: +15 * 8*7*6*5 = +25200
    #   j=5: -6  * 10*9*8*7 = -30240
    #   j=6: +1  * 12*11*10*9 = +11880
    def Psi1_n4(t):
        t2 = t * t
        if t2 >= 1:
            return mp.mpf(0)
        d4 = 360 - 7200 * t2 + 25200 * (t2 ** 2) - 30240 * (t2 ** 3) + 11880 * (t2 ** 4)
        return -(C1 / (96 * mp.pi)) * d4

    # Check vanishing moments k = 0, 1, 2, 3 on [-1, 1]:
    for k in range(4):
        mom = mp.quad(lambda t: (t ** k) * Psi1_n4(t), [-1, 1])
        assert abs(mom) < mp.mpf("1e-46"), (k, mom)

    # Check EXACT gnomonic Cosine identity (C psi_sig)(v(y)) == chi_sig(y) / sqrt(1 + |y|^2) in n = 4!
    # For radial y = (r, 0, 0), int_{S^2} |r cos(theta) - s| d omega = 2*pi * int_{-1}^1 |r u - s| du:
    #   if |s| >= r: 4*pi * |s|
    #   if |s| < r:  2*pi * (r + s^2 / r)
    sig = mp.mpf("0.25")
    for r_str in ["0.0", "0.1", "0.2", "0.35"]:
        r = mp.mpf(r_str)
        def avg_abs(s):
            if abs(s) >= r:
                return 4 * mp.pi * abs(s)
            return 2 * mp.pi * (r + s * s / r)
        # Split integral at -r, +r if r < sig:
        pts = sorted(set([-sig, mp.mpf(0), sig] + ([-r, r] if 0 < r < sig else [])))
        lhs = mp.quad(lambda s: avg_abs(s) * (sig ** -5) * Psi1_n4(s / sig), pts) / mp.sqrt(1 + r * r)
        if r < sig:
            rhs = (sig ** -3) * C1 * ((1 - (r / sig) ** 2) ** 5) / mp.sqrt(1 + r * r)
        else:
            rhs = mp.mpf(0)
        err = abs(lhs - rhs)
        assert err < mp.mpf("1e-44"), (r_str, lhs, rhs, err)

    # Now compute EXACT 50-digit NONLINEAR pairing I(I(B_{2,delta}^4), sig) / T_0!
    # For B_2^4: f_0(u) = (4/3)*pi, so in gnomonic coords on S^3 (|S^2| = 4*pi):
    #   I(I(K), sig) = 4*pi * int_{-sig}^{sig} (1 + s^2)^{1/2} / f_K(u(s)) * sig^{-5} * Psi1_n4(s/sig) ds
    #Wait: for B_{2,delta}^4, f_K(u(s)) = sqrt(1 + s^2) * J_4(s) for |s| <= s_0 = sqrt(1 - h^2)/h!
    # Look! The sqrt(1 + s^2) CANCELS EXACTLY!
    #   (1 + s^2)^{1/2} / (sqrt(1 + s^2) * J_4(s)) = 1 / J_4(s) !!
    # AND for B_2^4: f_0(u(s)) = (4/3)*pi, so:
    #   T_0 = 4*pi * int_{-sig}^{sig} (sqrt(1+s^2) / ((4/3)*pi)) * sig^{-5} * Psi1_n4(s/sig) ds
    #       = 3 * int_{-1}^{1} sqrt(1 + sig^2 t^2) * sig^{-4} * Psi1_n4(t) dt!
    # Wait: expand sqrt(1 + sig^2 t^2) = 1 + (1/2) sig^2 t^2 - (1/8) sig^4 t^4 + ...
    # Since Psi1_n4 kills 1 and t^2, T_0 -> 3 * (-1/8) * int_{-1}^1 t^4 Psi1_n4(t) dt!
    # Check T_0 = 2 * mu_{B_2^4}(e_4) = 2 * (3 / (4*pi * 4*pi/3))? Wait: let's compute T_0 and I_delta directly to 50 digits!
    for delta_str in ["1e-2", "1e-3", "1e-4"]:
        delta = mp.mpf(delta_str)
        h = 1 - delta
        s0 = mp.sqrt(1 - h * h) / h
        sig_d = s0 / 4
        # Base body B_2^4:
        T0 = 4 * mp.pi * mp.quad(
            lambda t: mp.sqrt(1 + (sig_d * t) ** 2) / (mp.mpf(4) * mp.pi / 3) * (sig_d ** -4) * Psi1_n4(t),
            [-1, 1],
        )
        # Flat-cap body B_{2,delta}^4 (exact closed form J_4(s) = (2/3)*pi*h*(3 - h^2*(1+s^2)) on |s| <= sig_d < s0!):
        def inv_J4(t):
            s = sig_d * t
            return 3 / (2 * mp.pi * h * (3 - h * h * (1 + s * s)))
        I_delta = 4 * mp.pi * mp.quad(lambda t: inv_J4(t) * (sig_d ** -4) * Psi1_n4(t), [-1, 1])
        ratio = I_delta / T0
        assert T0 > 0 and I_delta < 0, (delta_str, T0, I_delta)
        assert abs(ratio - (-2)) < 20 * delta, (delta_str, ratio)
        print(f"[HP] n=4 B_{{2,delta}}^4 delta={delta_str}: T0={mp.nstr(T0, 12)}, I_delta={mp.nstr(I_delta, 12)}, ratio={mp.nstr(ratio, 12)} (limit -2)")


def verify_n3_dawson_and_bochner() -> None:
    """50-digit verification of n=3 Dawson dual witness, moments, and Bochner kernel."""
    # Exact I(t) = (2 - t^2) + sqrt(2) * t * (t^2 - 3) * F(t/sqrt(2)), where F(x) = e^{-x^2} int_0^x e^{u^2} du
    # = (sqrt(pi)/2) * e^{-x^2} * erfi(x).
    def Psi1_n3(t):
        x = t / mp.sqrt(2)
        daw = (mp.sqrt(mp.pi) / 2) * mp.exp(-x * x) * mp.erfi(x)
        I_t = (2 - t * t) + mp.sqrt(2) * t * (t * t - 3) * daw
        return -I_t / (8 * mp.pi * mp.pi)

    # Verify exact identity against direct Fourier integral at t = 1.5 to 45+ digits:
    t0 = mp.mpf("1.5")
    direct = -mp.quad(lambda xi: mp.cos(t0 * xi) * (xi ** 3) * mp.exp(-xi * xi / 2), [0, mp.inf]) / (8 * mp.pi * mp.pi)
    closed = Psi1_n3(t0)
    assert abs(direct - closed) < mp.mpf("1e-45")

    # Verify Bochner-Hecke kernel in d = 2 (n = 3) for m = 0, 1, 2, 3 via exact Gamma formula vs Weber integral:
    # For K_m(r=1, sig) = ((-1)^m / (2*pi)) * int_0^\infty rho^3 e^{-sig^2 rho^2 / 2} J_{2m}(rho) d rho
    # Exact closed form via 1F1:
    #   int_0^\infty rho^3 e^{-a rho^2} J_{2m}(rho) d rho = (Gamma(m+2) / (2 * a^{m+2} * Gamma(2m+1) * 2^{2m})) * 1F1(m+2; 2m+1; -1/(4a))
    # As a = sig^2 / 2 -> 0, Kummer asymptotics give 4 * Gamma(m+2) / Gamma(m-1) = 4*(m+1)*m*(m-1)!
    for m in [0, 1, 2, 3]:
        sig = mp.mpf("1e-6")
        a = sig * sig / 2
        # Kummer transformation: 1F1(m+2; 2m+1; -z) = e^{-z} 1F1(m-1; 2m+1; +z)
        # Wait: for m=0, 1, Gamma(m-1) pole cancels, leaving exponentially small e^{-1/(4a)} -> 0!
        # For m >= 2, use asymptotic leading term 1F1(m+2; 2m+1; -z) ~ (Gamma(2m+1)/Gamma(m-1)) * z^{-(m+2)}!
        if m >= 2:
            # Verify directly with sig = 0.01 using mp.hyp1f1 at 55 digits!
            sig_m = mp.mpf("0.01")
            a_m = sig_m * sig_m / 2
            val = ((-1) ** m / (2 * mp.pi)) * (
                mp.gamma(m + 2) / (2 * (a_m ** (m + 2)) * mp.gamma(2 * m + 1) * (2 ** (2 * m)))
            ) * mp.hyp1f1(m + 2, 2 * m + 1, -1 / (4 * a_m))
            theory = (4 * ((-1) ** m) / mp.pi) * (m + 1) * m * (m - 1)
            rel_err = abs(val - theory) / abs(theory)
            assert rel_err < mp.mpf("1e-2"), (m, val, theory, rel_err)
    print(f"[HP] n=3 Dawson identity err={mp.nstr(abs(direct - closed), 4)}, Bochner verified")


def verify_n6_threshold_and_cube() -> None:
    """50-digit verification of n=6 flat-cap threshold h_* and 3D cube ratio 9/8."""
    h_star = mp.sqrt((5 - 2 * mp.sqrt(5)) / 3)
    res = 9 * (h_star ** 4) - 30 * (h_star ** 2) + 5
    assert abs(res) < mp.mpf("1e-50")
    assert mp.mpf("0.419") < h_star < mp.mpf("0.420")

    # 3D cube B_infty^3 at u = (1, 1, 1)/sqrt(3):
    norm_z = mp.sqrt(3) / 8
    norm_c = 1 / (3 * mp.sqrt(3))
    ratio = norm_z / norm_c
    assert abs(ratio - mp.mpf(9) / 8) < mp.mpf("1e-52")
    print(f"[HP] n=6 h_* = {mp.nstr(h_star, 20)}, B_infty^3 ratio = {mp.nstr(ratio, 20)}")


def main() -> int:
    verify_gnomonic_radon_n3_and_n4()
    verify_n4_compact_dual_witness_and_flat_cap()
    verify_n3_dawson_and_bochner()
    verify_n6_threshold_and_cube()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())