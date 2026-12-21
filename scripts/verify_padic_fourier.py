import numpy as np


def run_2d_ifs_fft(p, A0, t0, A1, t1, max_m, label):
    print(f"\n=== {label} (p={p}) ===")
    print(f"A0={A0.tolist()}, t0={t0.tolist()} | A1={A1.tolist()}, t1={t1.tolist()}")
    results = []
    for m in range(1, max_m + 1):
        M = p ** m
        grid = np.zeros((M, M), dtype=np.float64)
        grid[0, 0] = 1.0
        # Since both A0, A1 lie in p * M_2(Z_p), m iterations produce the exact projection mu_m on (Z/p^m Z)^2.
        for _ in range(m):
            nz_x, nz_y = np.nonzero(grid)
            vals = grid[nz_x, nz_y]
            new_grid = np.zeros((M, M), dtype=np.float64)
            x0 = (A0[0, 0] * nz_x + A0[0, 1] * nz_y + t0[0]) % M
            y0 = (A0[1, 0] * nz_x + A0[1, 1] * nz_y + t0[1]) % M
            np.add.at(new_grid, (x0, y0), 0.5 * vals)
            x1 = (A1[0, 0] * nz_x + A1[0, 1] * nz_y + t1[0]) % M
            y1 = (A1[1, 0] * nz_x + A1[1, 1] * nz_y + t1[1]) % M
            np.add.at(new_grid, (x1, y1), 0.5 * vals)
            grid = new_grid

        phi = np.abs(np.fft.fft2(grid))
        idx = np.arange(M)
        X, Y = np.meshgrid(idx, idx, indexing="ij")
        prim_mask = ((X % p) != 0) | ((Y % p) != 0)
        prim_phi = phi[prim_mask]
        max_prim = float(np.max(prim_phi))
        # Deterministic tie-breaking among numerical maximizers within 1e-12: pick lexicographically smallest (px, py)
        # in the centered representative set (-M/2, M/2].
        ties = np.flatnonzero(prim_phi >= max_prim - 1e-12)
        cand_coords = []
        xs_prim = X[prim_mask]
        ys_prim = Y[prim_mask]
        for idx_t in ties:
            px_t = int(xs_prim[idx_t])
            py_t = int(ys_prim[idx_t])
            if px_t > M // 2:
                px_t -= M
            if py_t > M // 2:
                py_t -= M
            cand_coords.append((abs(px_t) + abs(py_t), px_t, py_t))
        cand_coords.sort()
        _, px, py = cand_coords[0]

        E_m = float(np.sum(phi ** 2))
        supp = int(np.count_nonzero(grid))
        eff_delta = -np.log(max_prim) / np.log(M) if max_prim > 0 else 999.0
        print(
            f"  m={m} M={M:4d} (M^2={M*M:7d}) | supp={supp:4d} | E_m={E_m:11.2f} | "
            f"max_prim={max_prim:.6f} (eff_delta={eff_delta:.4f}) at xi=({px:4d},{py:4d})"
        )
        results.append((m, M, supp, E_m, max_prim, eff_delta, (px, py)))
    return results


def test_corollary2_equidistribution_3adic():
    # Positive test for Corollary 2: {3^{-n} x}_3 in T^2 for typical x drawn from mu
    print("\n=== Corollary 2 Quantitative Equidistribution Check (p=3, A = 3^{-1} I_2) ===")
    p = 3
    rng = np.random.default_rng(42)
    N_digits = 250
    M_big = p ** N_digits
    n_samples = 400
    hs = [(1, 0), (0, 1), (1, 1), (1, -1)]
    Ns = [25, 50, 100, 200]
    sq_sums = {(h, N): 0.0 for h in hs for N in Ns}
    for _ in range(n_samples):
        x0, x1 = 0, 0
        bits = rng.integers(0, 2, size=N_digits)
        for b in bits:
            if b == 0:
                x0, x1 = (3 * x0) % M_big, (9 * x1) % M_big
            else:
                x0, x1 = (-3 * x0 + 6 * x1 + 1) % M_big, (-12 * x0 + 15 * x1) % M_big
        y0, y1 = 0.0, 0.0
        tmp0, tmp1 = x0, x1
        sums = {h: 0.0 + 0.0j for h in hs}
        for n in range(1, max(Ns) + 1):
            d0 = tmp0 % 3
            tmp0 //= 3
            d1 = tmp1 % 3
            tmp1 //= 3
            y0 = (y0 + d0) / 3.0
            y1 = (y1 + d1) / 3.0
            for h in hs:
                phase = 2.0 * np.pi * (h[0] * y0 + h[1] * y1)
                sums[h] += np.exp(1j * phase)
            if n in Ns:
                for h in hs:
                    sq_sums[(h, n)] += abs(sums[h] / n) ** 2
    for N in Ns:
        vals = [f"h={h}: rms={np.sqrt(sq_sums[(h, N)] / n_samples):.4f} (N^-0.5={N**-0.5:.4f})" for h in hs]
        print(f"  N={N:3d} | " + " | ".join(vals))


def test_subfield_counterexample_Q9():
    """
    Negative Control N2: Genuine exact transfer-operator iteration in O_K^2 / 3^m O_K^2
    for the unramified quadratic extension K = Q_3(sqrt(2)), O_K = Z_3 + Z_3*sqrt(2).

    Each point x = (x1, x2) in O_K^2 is represented explicitly by 4 coordinates
    (a1, b1, a2, b2) in (Z/3^m Z)^4 corresponding to (a1 + b1*sqrt(2), a2 + b2*sqrt(2)).
    Multiplication in O_K uses (u + v*sqrt(2))*(a + b*sqrt(2)) = (u*a + 2*v*b) + (u*b + v*a)*sqrt(2),
    and the field trace is Tr_{K/Q_3}(u + v*sqrt(2)) = 2*u.

    We run the exact stationary distribution of IFS P2 (with Q_3-coefficients embedded into O_K^2)
    on this 4-coordinate O_K^2 state space, and evaluate the EXACT K-Fourier transform
        hat_mu_K(xi) = sum_x mu_K(x) * exp(2*pi*i * {Tr_{K/Q_3}(<xi, x>)}_3)
    along TWO contrasting frequency rays on the EXACT SAME computed measure mu_K:
      (a) Trace-zero ray xi_zero = 3^{-m} * sqrt(2) * e_1  (Tr_{K/Q_3}(sqrt(2)) = 0 -> |hat_mu_K| = 1.000000);
      (b) Non-zero-trace ray xi_non = 3^{-m} * 1 * e_1     (Tr_{K/Q_3}(1) = 2 != 0 -> genuine decay!).
    """
    print("\n=== Negative Control N2: Exact O_K^2 Transfer Operator in K = Q_3(sqrt(2)) ===")
    p = 3
    A0 = [[3, 0], [0, 9]]
    A1 = [[-3, 6], [-12, 15]]
    t0 = (0, 0, 0, 0)  # (0 + 0*sqrt(2), 0 + 0*sqrt(2))
    t1 = (1, 0, 0, 0)  # (1 + 0*sqrt(2), 0 + 0*sqrt(2))

    for m in range(1, 7):
        M = p ** m
        # Exact sparse distribution on (Z/3^m Z)^4 = O_K^2 / 3^m O_K^2
        # Start from an arbitrary non-subfield initial point (0 + 1*sqrt(2), 0 + 1*sqrt(2))
        # so the b-coordinates are genuinely nonzero before contraction drives the stationary measure into Z_3^2!
        dist = {(0, 1 % M, 0, 1 % M): 1.0}
        for _ in range(m):
            nxt = {}
            for (a1, b1, a2, b2), w in dist.items():
                # Branch 0: A0 acts linearly on both Z_3-components (a, b) of O_K^2
                na1 = (A0[0][0] * a1 + A0[0][1] * a2 + t0[0]) % M
                nb1 = (A0[0][0] * b1 + A0[0][1] * b2 + t0[1]) % M
                na2 = (A0[1][0] * a1 + A0[1][1] * a2 + t0[2]) % M
                nb2 = (A0[1][0] * b1 + A0[1][1] * b2 + t0[3]) % M
                k0 = (na1, nb1, na2, nb2)
                nxt[k0] = nxt.get(k0, 0.0) + 0.5 * w

                # Branch 1: A1 acts linearly on O_K^2
                ma1 = (A1[0][0] * a1 + A1[0][1] * a2 + t1[0]) % M
                mb1 = (A1[0][0] * b1 + A1[0][1] * b2 + t1[1]) % M
                ma2 = (A1[1][0] * a1 + A1[1][1] * a2 + t1[2]) % M
                mb2 = (A1[1][0] * b1 + A1[1][1] * b2 + t1[3]) % M
                k1 = (ma1, mb1, ma2, mb2)
                nxt[k1] = nxt.get(k1, 0.0) + 0.5 * w
            dist = nxt

        # Evaluate exact K-Fourier transform at xi_zero = 3^{-m} * (0 + 1*sqrt(2), 0)
        # and at xi_non = 3^{-m} * (1 + 0*sqrt(2), 0) using exact O_K multiplication and trace:
        #   (u + v*sqrt(2)) * (a1 + b1*sqrt(2)) = (u*a1 + 2*v*b1) + (u*b1 + v*a1)*sqrt(2)
        #   Tr_{K/Q_3}(...) = 2 * (u*a1 + 2*v*b1)
        def eval_ok_fourier(u1, v1, u2, v2):
            acc = 0.0 + 0.0j
            for (a1, b1, a2, b2), w in dist.items():
                real_part = (u1 * a1 + 2 * v1 * b1 + u2 * a2 + 2 * v2 * b2) % M
                tr_num = (2 * real_part) % M
                acc += w * np.exp(2j * np.pi * (tr_num / M))
            return abs(acc)

        hat_zero_ray = eval_ok_fourier(0, 1, 0, 0)  # xi = 3^{-m} * sqrt(2) * e_1
        hat_unit_ray = eval_ok_fourier(1, 0, 0, 0)  # xi = 3^{-m} * 1 * e_1 (contrast ray!)
        hat_diag_ray = eval_ok_fourier(1, 1, 0, 0)  # xi = 3^{-m} * (1 + sqrt(2)) * e_1
        print(
            f"  m={m} (||xi||_K = 9^{m} = {9**m:6d}, |supp|={len(dist):3d}): "
            f"|hat_mu_K(3^-{m} sqrt(2) e1)| = {hat_zero_ray:.6f} | "
            f"|hat_mu_K(3^-{m} e1)| = {hat_unit_ray:.6f} | "
            f"|hat_mu_K(3^-{m} (1+sqrt(2)) e1)| = {hat_diag_ray:.6f}"
        )


if __name__ == "__main__":
    # Positive Case P1: p = 2 (verifies Theorem 1 holds even for p = 2)
    run_2d_ifs_fft(
        2,
        np.array([[2, 0], [0, 4]], dtype=np.int64),
        np.array([0, 0], dtype=np.int64),
        np.array([[0, 2], [-4, 6]], dtype=np.int64),
        np.array([1, 0], dtype=np.int64),
        max_m=8,
        label="Positive Case P1: Anisotropic Strongly Irreducible Proximal IFS on Z_2^2",
    )

    # Positive Case P2: p = 3 up to m = 6 (729^2 = 531,441 grid points)
    run_2d_ifs_fft(
        3,
        np.array([[3, 0], [0, 9]], dtype=np.int64),
        np.array([0, 0], dtype=np.int64),
        np.array([[-3, 6], [-12, 15]], dtype=np.int64),
        np.array([1, 0], dtype=np.int64),
        max_m=6,
        label="Positive Case P2: Anisotropic Strongly Irreducible Proximal IFS on Z_3^2",
    )

    # Positive Case P3: p = 5 up to m = 4 (625^2 = 390,625 grid points)
    run_2d_ifs_fft(
        5,
        np.array([[5, 0], [0, 25]], dtype=np.int64),
        np.array([0, 0], dtype=np.int64),
        np.array([[-15, 20], [-40, 45]], dtype=np.int64),
        np.array([1, 0], dtype=np.int64),
        max_m=4,
        label="Positive Case P3: Anisotropic Strongly Irreducible Proximal IFS on Z_5^2",
    )

    # Negative Control N1: Violating strong irreducibility (reducible diagonal IFS on Z_3^2)
    run_2d_ifs_fft(
        3,
        np.array([[3, 0], [0, 9]], dtype=np.int64),
        np.array([0, 0], dtype=np.int64),
        np.array([[3, 0], [0, 9]], dtype=np.int64),
        np.array([1, 1], dtype=np.int64),
        max_m=5,
        label="Negative Control N1: Reducible Diagonal IFS on Z_3^2 (Violates Strong Irreducibility)",
    )

    # Negative Control N2: Genuine O_K^2 transfer operator in K = Q_3(sqrt(2))
    test_subfield_counterexample_Q9()

    # Corollary 2 check
    test_corollary2_equidistribution_3adic()
