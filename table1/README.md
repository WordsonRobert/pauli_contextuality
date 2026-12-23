# Table 1 of the cubic-trace note

`recompute_table1.py` reproduces Table 1 of *Contextuality degrees of multi-qubit Pauli configurations as cubic
traces*. It needs numpy only and runs in a few seconds.

```bash
python3 recompute_table1.py
```

For each configuration X it rebuilds the following from scratch:
- the points;
- all lines {a, b, a+b} and their signs χ (from P_a P_b = χ P_{a+b});
- the assignment g;
- the number of violated lines;
- the explicit 2^N × 2^N matrix M_g = Σ g(a) P_a, with its cubic trace and spectrum.

It then checks Theorem 1, viol(g) = |L|/2 − tr(M_g³)/(12·2^N), and compares every entry with the table.

## Where the assignments come from

| row | assignment g |
|---|---|
| Q⁺(3,2), W(3,2) | all +1 (violates exactly the negative lines) |
| W(5,2) | `../certificates/witness_W5_2.txt` |
| Q⁺(5,2), Q⁻(5,2) | restriction of the W(5,2) assignment |
| Q⁺(7,2), Q⁻(7,2), W(7,2) | `../certificates/witness_Qp7_2.txt`, `witness_Qm7_2.txt`, `witness_W7_2.txt` |
| Q⁺(9,2), Q⁻(9,2), W(9,2) | `../certificates/witness_Qp9_2.txt`, `witness_Qm9_2.txt`, `witness_W9_2.txt` |
| X₄₉₆ | `../certificates/flat5_496.json` (labels, assignment, and the numerical flat state) |
| W(11,2) | tensor square h₁ ⊗ h₁ of the W(5,2) assignment, with h₁(I) = +1 (Proposition 6) |

Witness files hold one bit per point, and the value is (−1)^bit. Points are listed in lexicographic order of the
vectors (x₁…x_N, z₁…z_N), as in `../certificates/certify.py`. The quadrics are q⁺ = x·z and q⁻ = x·z + x₁ + z₁.

## Expected output

```
[PASS] Q+(3,2)  N=2  |X|=    9  |L|=       6  viol=      1  tr(M^3)=        96  spec: 5, -1^2, -3
[PASS] W(3,2)   N=2  |X|=   15  |L|=      15  viol=      3  tr(M^3)=       216  spec: 6.4641, -0.4641, -3^2
[PASS] W(5,2)   N=3  |X|=   63  |L|=     315  viol=     63  tr(M^3)=      9072  spec: 21, -3^7
[PASS] Q+(5,2)  N=3  |X|=   35  |L|=     105  viol=     21  tr(M^3)=      3024  spec: 14.6569, 3.3431, -3^6
[PASS] Q-(5,2)  N=3  |X|=   27  |L|=      45  viol=      9  tr(M^3)=      1296  spec: 9^2, -3^6
[PASS] Q+(7,2)  N=4  |X|=  135  |L|=    1575  viol=    315  tr(M^3)=     90720  spec: 45, -3^15
[PASS] Q-(7,2)  N=4  |X|=  119  |L|=    1071  viol=    315  tr(M^3)=     42336  spec: 28.1833^2, -3^12, -10.1833^2
[PASS] W(7,2)   N=4  |X|=  255  |L|=    5355  viol=   1575  tr(M^3)=    211680  spec: 60.1918, -3^14, -18.1918
[PASS] Q+(9,2)  N=5  |X|=  527  |L|=   23715  viol=   6975  tr(M^3)=   1874880  spec: 124.196, -3^30, -34.196
[PASS] Q-(9,2)  N=5  |X|=  495  |L|=   19635  viol=   7087  tr(M^3)=   1048512  spec: 82.0964^2, -3^26, -13.3465^2, -29.7498^2
[PASS] W(9,2)   N=5  |X|= 1023  |L|=   86955  viol=  31479  tr(M^3)=   4607424  spec: 168.902, -3^29, -23.7301, -58.1719
[PASS] X496     N=5  |X|=  496  |L|=   10880  viol=    480  tr(M^3)=   1904640  spec: 124, -4^31
[PASS] W(11,2)  N=6  |X|= 4095  |L|= 1396395  viol= 553140  tr(M^3)= 111404160  spec: 483, 3^49, -45^14

13/13 rows reproduce Table 1 and satisfy viol = |L|/2 - tr(M^3)/(12*2^N)
```

The irrational eigenvalues are 3 ± 2√3, 9 ± 4√2, 9 ± 4√23, 21 ± 16√6 and 45 ± 56√2, as in the table.
