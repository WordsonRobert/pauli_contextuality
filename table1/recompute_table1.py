#!/usr/bin/env python3
"""Recompute Table 1 of the note "Contextuality degrees of multi-qubit Pauli configurations as cubic traces".

For every configuration X it rebuilds, from scratch:
  * the points of X (non-zero labels (x|z) in F_2^{2N}, filtered by the quadratic form),
  * all lines {a, b, a+b} of X (commuting triples) and their signs chi = +-1 (P_a P_b = chi P_{a+b}),
  * the assignment g : X -> {+-1} stored in ../certificates or derived as described below,
  * viol(g), the number of lines with chi g(a) g(b) g(c) = -1,
  * the matrix M_g = sum_a g(a) P_a (explicit 2^N x 2^N complex matrix), tr(M_g^3) and its spectrum,
and checks Theorem 1:  viol(g) = |L|/2 - tr(M_g^3) / (12 * 2^N).

Conventions (same as certificates/certify.py): a label is a 0/1 vector (x_1..x_N, z_1..z_N),
P(x|z) = i^{x.z} X^x Z^z, points are listed in lexicographic order of these vectors.
Requires numpy only.  Runtime: a few seconds.
"""
import itertools, json, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, "..", "certificates")


def labels(N, kind):
    vecs = [np.array(t, dtype=np.int64) for t in itertools.product([0, 1], repeat=2 * N) if any(t)]
    def q(p):
        x, z = p[:N], p[N:]
        if kind == "W":
            return 0
        if kind == "Q+":
            return int(x @ z) % 2
        if kind == "Q-":
            return (int(x @ z) + int(x[0]) + int(z[0])) % 2
    return [p for p in vecs if q(p) == 0]


def to_xz(points, N):
    P = np.array(points, dtype=np.int64)
    w = 1 << np.arange(N)
    return P[:, :N] @ w, P[:, N:] @ w          # integer x and z parts, qubit k <-> bit k


def popcount(a):
    a = np.asarray(a, dtype=np.int64)
    c = np.zeros_like(a)
    while a.any():
        c += a & 1
        a = a >> 1
    return c


def lines_and_signs(xs, zs, N):
    """All lines {i<j<k} of the induced configuration, with chi = +-1."""
    n = len(xs)
    key = np.full(1 << (2 * N), -1, dtype=np.int64)
    code = xs | (zs << N)
    key[code] = np.arange(n)
    y = popcount(xs & zs)
    L, S = [], []
    for i in range(n - 1):
        j = np.arange(i + 1, n)
        om = (popcount(xs[i] & zs[j]) + popcount(zs[i] & xs[j])) % 2
        j = j[om == 0]
        k = key[code[i] ^ code[j]]
        ok = k > j
        j, k = j[ok], k[ok]
        # P_a P_b = i^{ph} P_{a+b},  ph = y(a) + y(b) + 2 z_a.x_b - y(a+b)  (mod 4), here ph in {0, 2}
        ph = (y[i] + y[j] + 2 * popcount(zs[i] & xs[j]) - y[k]) % 4
        L.append(np.stack([np.full_like(j, i), j, k], axis=1))
        S.append(np.where(ph == 0, 1, -1))
    return np.concatenate(L), np.concatenate(S)


def pauli_sum(xs, zs, g, N):
    d = 1 << N
    M = np.zeros((d, d), dtype=complex)
    cols = np.arange(d)
    ipow = np.array([1, 1j, -1, -1j])
    y = popcount(xs & zs)
    for x, z, yy, ga in zip(xs, zs, y, g):
        ph = (yy + 2 * popcount(z & cols)) % 4       # P|c> = i^{y + 2 z.c} |c xor x>
        M[cols ^ x, cols] += ga * ipow[ph]
    return M


def read_bits(name):
    with open(os.path.join(CERT, name)) as f:
        return np.array([int(t) for t in f.read().split()], dtype=np.int64)


def spectrum_str(ev):
    ev = np.round(np.sort(ev)[::-1], 4)
    vals, counts = np.unique(ev, return_counts=True)
    order = np.argsort(-vals)
    return ", ".join(f"{vals[o]:g}" + (f"^{counts[o]}" if counts[o] > 1 else "") for o in order)


def row(name, N, xs, zs, g, expect):
    d = 1 << N
    L, S = lines_and_signs(xs, zs, N)
    prod = S * g[L[:, 0]] * g[L[:, 1]] * g[L[:, 2]]
    viol = int((prod == -1).sum())
    M = pauli_sum(xs, zs, g, N)
    tr3 = np.trace(M @ M @ M).real
    ev = np.linalg.eigvalsh(M)
    identity_ok = abs(len(L) / 2 - tr3 / (12 * d) - viol) < 1e-6 and abs(tr3 / (6 * d) - prod.sum()) < 1e-6
    got = (len(xs), len(L), viol, int(round(tr3)))
    ok = identity_ok and got == expect
    print(f"[{'PASS' if ok else 'FAIL'}] {name:8s} N={N}  |X|={got[0]:5d}  |L|={got[1]:8d}  viol={got[2]:7d}"
          f"  tr(M^3)={got[3]:10d}  spec: {spectrum_str(ev)}")
    return ok, g


def main():
    rows = []
    out = {}

    def geo(kind, N):
        pts = labels(N, kind)
        xs, zs = to_xz(pts, N)
        return pts, xs, zs

    # ---- two qubits: all-ones assignments (violate exactly the negative lines)
    for kind, nm, exp in [("Q+", "Q+(3,2)", (9, 6, 1, 96)), ("W", "W(3,2)", (15, 15, 3, 216))]:
        pts, xs, zs = geo(kind, 2)
        g = np.ones(len(xs), dtype=np.int64)
        ok, g = row(nm, 2, xs, zs, g, exp); rows.append(ok); out[nm] = (pts, g)

    # ---- three qubits: the optimal W(5,2) witness and its restrictions to the quadrics
    ptsW, xsW, zsW = geo("W", 3)
    gW = 1 - 2 * read_bits("witness_W5_2.txt")
    ok, _ = row("W(5,2)", 3, xsW, zsW, gW, (63, 315, 63, 9072)); rows.append(ok); out["W(5,2)"] = (ptsW, gW)
    idx = {p.tobytes(): i for i, p in enumerate(ptsW)}
    for kind, nm, exp in [("Q+", "Q+(5,2)", (35, 105, 21, 3024)), ("Q-", "Q-(5,2)", (27, 45, 9, 1296))]:
        pts, xs, zs = geo(kind, 3)
        g = np.array([gW[idx[p.tobytes()]] for p in pts])
        ok, _ = row(nm, 3, xs, zs, g, exp); rows.append(ok); out[nm] = (pts, g)

    # ---- four and five qubits: stored witnesses (one bit per point, value (-1)^bit)
    for kind, N, file, nm, exp in [
            ("Q+", 4, "witness_Qp7_2.txt", "Q+(7,2)", (135, 1575, 315, 90720)),
            ("Q-", 4, "witness_Qm7_2.txt", "Q-(7,2)", (119, 1071, 315, 42336)),
            ("W", 4, "witness_W7_2.txt", "W(7,2)", (255, 5355, 1575, 211680)),
            ("Q+", 5, "witness_Qp9_2.txt", "Q+(9,2)", (527, 23715, 6975, 1874880)),
            ("Q-", 5, "witness_Qm9_2.txt", "Q-(9,2)", (495, 19635, 7087, 1048512)),
            ("W", 5, "witness_W9_2.txt", "W(9,2)", (1023, 86955, 31479, 4607424))]:
        pts, xs, zs = geo(kind, N)
        g = 1 - 2 * read_bits(file)
        ok, _ = row(nm, N, xs, zs, g, exp); rows.append(ok); out[nm] = (pts, g)

    # ---- the five-qubit configuration X_496 (labels a = x | z<<5, qubit i <-> bit i)
    d = json.load(open(os.path.join(CERT, "flat5_496.json")))
    a = np.array(d["X"], dtype=np.int64)
    xs, zs = a & 31, a >> 5
    g = np.array(d["g"], dtype=np.int64)
    ok, _ = row("X496", 5, xs, zs, g, (496, 10880, 480, 1904640)); rows.append(ok)

    # ---- six qubits: tensor square h1 (x) h1 of the optimal W(5,2) assignment, h1(0) = 1 (Proposition 6)
    h1 = {(int(x), int(z)): int(v) for x, z, v in zip(xsW, zsW, gW)}
    h1[(0, 0)] = 1
    pts, xs, zs = geo("W", 6)
    g = np.array([h1[(int(x) & 7, int(z) & 7)] * h1[(int(x) >> 3, int(z) >> 3)] for x, z in zip(xs, zs)])
    ok, _ = row("W(11,2)", 6, xs, zs, g, (4095, 1396395, 553140, 111404160)); rows.append(ok)

    print(f"\n{sum(rows)}/{len(rows)} rows reproduce Table 1 and satisfy viol = |L|/2 - tr(M^3)/(12*2^N)")
    sys.exit(0 if all(rows) else 1)


if __name__ == "__main__":
    main()
