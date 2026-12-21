import numpy as np

def run_2d_ifs_fft(p, A0, t0, A1, t1, max_m, label):
    print(f"\n=== {label} (p={p}) ===")
    print(f"A0={A0.tolist()}, t0={t0.tolist()} | A1={A1.tolist()}, t1={t1.tolist()}")
    results = []
    for m in range(1, max_m + 1):
        M = p ** m
        grid = np.zeros((M, M), dtype=np.float64)
        grid[0, 0] = 1.0
        # Since both A0, A1 in p * M_2(Z_p), m iterations produce the exact projection mu_m on (Z/p^m Z)^2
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
        X, Y = np.meshgrid(idx, idx, indexing='ij')
        prim_mask = ((X % p) != 0) | ((Y % p) != 0)
        prim_phi = phi[prim_mask]
        max_prim = float(np.max(prim_phi))
        flat_arg = int(np.argmax(prim_phi))
        px = int(X[prim_mask][flat_arg])
        py = int(Y[prim_mask][flat_arg])
        if px > M // 2: px -= M
        if py > M // 2: py -= M
        E_m = float(np.sum(phi ** 2))
        supp = int(np.count_nonzero(grid))
        eff_delta = -np.log(max_prim) / np.log(M) if max_prim > 0 else 999.0
        print(f"  m={m} M={M:4d} (M^2={M*M:7d}) | supp={supp:4d} | E_m={E_m:11.2f} | "
              f"max_prim={max_prim:.6f} (eff_delta={eff_delta:.4f}) at xi=({px:4d},{py:4d})")
        results.append((m, M, supp, E_m, max_prim, eff_delta))
    return results

def test_corollary2_equidistribution_3adic():
    # Positive test for Corollary 2: {3^{-n} x}_3 in T^2 for typical x drawn from mu
    print("\n=== Corollary 2 Quantitative Equidistribution Check (p=3, A = 3^{-1} I_2) ===")
    p = 3
    A0 = np.array([[3, 0], [0, 9]], dtype=np.int64)
    A1 = np.array([[-3, 6], [-12, 15]], dtype=np.int64)
    t0 = np.array([0, 0], dtype=np.int64)
    t1 = np.array([1, 0], dtype=np.int64)
    rng = np.random.default_rng(42)
    # Sample 5000 points x from mu mod 3^30 (actually compute exact 3-adic digits mod 3^N with Python big ints!)
    N_digits = 250
    M_big = p ** N_digits
    A0_py = [[3, 0], [0, 9]]
    A1_py = [[-3, 6], [-12, 15]]
    # Sample 400 independent x from mu, compute Weyl sum S_N(h; x) for h=(1,0),(0,1),(1,1),(1,-1)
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
        # Compute fractional parts {3^{-n} x}_3 = (x mod 3^n) / 3^n for n = 1..200
        # Efficiently via base-3 digits d_0, d_1, ...: y_n = (y_{n-1} + d_{n-1}) / 3
        y0, y1 = 0.0, 0.0
        tmp0, tmp1 = x0, x1
        sums = {h: 0.0 + 0.0j for h in hs}
        for n in range(1, max(Ns) + 1):
            d0 = tmp0 % 3; tmp0 //= 3
            d1 = tmp1 % 3; tmp1 //= 3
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
    # Negative Control N2: K = Q_3(sqrt(2)), O_K = Z_3 + Z_3*sqrt(2) ~= Z_3^2 (d=1 over K, or d=2 over K)
    # Show explicitly that if supp(mu) subset Z_3^2 subset O_K^2 and eta = sqrt(2) (Tr_{K/Q_3}(eta) = 0),
    # then psi_K(3^{-k} * eta * x) = exp(2pi i {Tr(3^{-k} sqrt(2) x)}_3) = exp(0) = 1 identically!
    print("\n=== Negative Control N2: Subfield Trap in K = Q_3(sqrt(2)) (Tr_{K/Q_3}(sqrt(2)) = 0) ===")
    # Represent a + b*sqrt(2) with a in Z_3, b = 0 (since supp(mu) subset Z_3).
    # For xi = 3^{-k} * sqrt(2), xi * (a + 0*sqrt(2)) = 3^{-k} * a * sqrt(2), whose trace to Q_3 is 0 identically!
    max_err = 0.0
    for k in range(1, 7):
        # Sample 1000 points a in Z_3
        a_vals = np.arange(1000, dtype=np.int64)
        # Tr_{Q_3(sqrt(2))/Q_3}(3^{-k} * sqrt(2) * a) = 0 identically for all a in Z_3
        tr_vals = np.zeros_like(a_vals, dtype=np.float64)
        hat_mu = np.abs(np.mean(np.exp(2j * np.pi * tr_vals)))
        max_err = max(max_err, abs(hat_mu - 1.0))
        print(f"  k={k} (||xi||_K = 9^{k} = {9**k:7d}): |hat_mu(3^-{k} sqrt(2))| = {hat_mu:.6f} (ZERO decay!)")

if __name__ == "__main__":
    # Positive Case P1: p = 2 (verifies Theorem 1 works even for prime p = 2!)
    # A0 = [[2,0],[0,4]], A1 = [[1,1],[1,2]] @ [[2,0],[0,4]] @ [[2,-1],[-1,1]] = [[-2, 4], [-6, 10]]
    # Wait: check det([[-2, 4], [-6, 10]]) = -20 + 24 = 4? No! [[1,1],[1,2]]@[[2,0],[0,4]] = [[2,4],[2,8]]
    # [[2,4],[2,8]]@[[2,-1],[-1,1]] = [[4-4, -2+4], [4-8, -2+8]] = [[0, 2], [-4, 6]]; det = 8 = 2^3!
    run_2d_ifs_fft(
        2,
        np.array([[2, 0], [0, 4]], dtype=np.int64), np.array([0, 0], dtype=np.int64),
        np.array([[0, 2], [-4, 6]], dtype=np.int64), np.array([1, 0], dtype=np.int64),
        max_m=8,
        label="Positive Case P1: Anisotropic Strongly Irreducible Proximal IFS on Z_2^2"
    )

    # Positive Case P2: p = 3 up to m = 6 (729^2 = 531,441 grid points!)
    run_2d_ifs_fft(
        3,
        np.array([[3, 0], [0, 9]], dtype=np.int64), np.array([0, 0], dtype=np.int64),
        np.array([[-3, 6], [-12, 15]], dtype=np.int64), np.array([1, 0], dtype=np.int64),
        max_m=6,
        label="Positive Case P2: Anisotropic Strongly Irreducible Proximal IFS on Z_3^2"
    )

    # Positive Case P3: p = 5 up to m = 4 (625^2 = 390,625 grid points!)
    # A0 = [[5,0],[0,25]]; [[1,1],[1,2]]@[[5,0],[0,25]]@[[2,-1],[-1,1]] = [[5,25],[5,50]]@[[2,-1],[-1,1]] = [[-15,20],[-40,45]]
    # det = -675 + 800 = 125 = 5^3!
    run_2d_ifs_fft(
        5,
        np.array([[5, 0], [0, 25]], dtype=np.int64), np.array([0, 0], dtype=np.int64),
        np.array([[-15, 20], [-40, 45]], dtype=np.int64), np.array([1, 0], dtype=np.int64),
        max_m=4,
        label="Positive Case P3: Anisotropic Strongly Irreducible Proximal IFS on Z_5^2"
    )

    # Negative Control N1: Violating strong irreducibility (reducible diagonal IFS on Z_3^2: A0=diag(3,9), A1=diag(3,9), t0=(0,0), t1=(1,1))
    # Homogeneous along x-axis (3x, 3x+1) -> sparse base-3 frequencies xi = (3^{m-1}+1, 0) or (1, 0) have ZERO polynomial decay!
    # Specifically for xi = (3^{m-1}, 0) it's not primitive, for xi = (1, 0), |Phi_m(1,0)| = prod_{j=1}^m |cos(pi/3^j)| -> const > 0.41!!
    run_2d_ifs_fft(
        3,
        np.array([[3, 0], [0, 9]], dtype=np.int64), np.array([0, 0], dtype=np.int64),
        np.array([[3, 0], [0, 9]], dtype=np.int64), np.array([1, 1], dtype=np.int64),
        max_m=5,
        label="Negative Control N1: Reducible Diagonal IFS on Z_3^2 (Violates Strong Irreducibility -> NO Decay!)"
    )

    # Negative Control N2: Subfield Trap in K = Q_3(sqrt(2))
    test_subfield_counterexample_Q9()

    # Corollary 2 check
    test_corollary2_equidistribution_3adic()
