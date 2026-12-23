# pauli_contextuality

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24567330.svg)](https://doi.org/10.5281/zenodo.24567330)

**How many contexts must a noncontextual model get wrong?** This repository holds the code, certificates and Lean 4
proofs behind our work on the contextuality degree of multi-qubit Pauli configurations:

- *Almost half wrong: the contextuality degree of multi-qubit Pauli configurations*, by Wordson, Savith A and
  C. Jerin Mahibha (the v1.0 manuscript, archived with v1.0 on Zenodo);
- *Contextuality degrees of multi-qubit Pauli configurations as cubic traces*, a short note in preparation. Its Table 1
  is reproduced in [`table1/`](table1/).

## Versions

| version | date | browse it | archive |
|---|---|---|---|
| **v2.0** (current) | 23 December 2026 | this branch, or [tag `v2.0`](https://github.com/WordsonRobert/pauli_contextuality/tree/v2.0) | [10.5281/zenodo.25558766](https://doi.org/10.5281/zenodo.25558766) |
| **v1.0** | 26 November 2026 | [tag `v1.0`](https://github.com/WordsonRobert/pauli_contextuality/tree/v1.0) (exactly as released) | [10.5281/zenodo.24567331](https://doi.org/10.5281/zenodo.24567331) |

All versions: [10.5281/zenodo.24567330](https://doi.org/10.5281/zenodo.24567330) (always resolves to the latest version).

[`CHANGELOG.md`](CHANGELOG.md) says exactly what v1.0 contained, what v2.0 adds, and the credits and corrections
relative to v1.0. The v1.0 tag is never moved, so anyone can still see the state of the work on 26 November 2026.

---

## The question in 30 seconds

Take some multi-qubit Pauli observables (like `XZ`, `YY`, `ZI`).

- A **context** is three of them that commute and multiply to `+I` or `−I`.
- A classical (noncontextual) hidden-variable model gives every observable a fixed value `±1`. On each context, the
  product of the three values should match the sign.
- Quantum mechanics always gets this right. A classical model cannot: some contexts come out wrong.
- The **contextuality degree** is the smallest number of wrong contexts that any classical assignment can achieve.

The smallest example is the Peres–Mermin square: 9 two-qubit observables and 6 contexts, and every classical model
gets at least 1 context wrong.

## The central identity

For a set X of N-qubit Paulis together with all of its contexts, and an assignment g : X → {±1}:

```
number of wrong contexts  =  |contexts|/2  −  tr(M_g³) / (12 · 2^N),        M_g = Σ_a g(a) P_a
```

So the degree is fixed by the largest cubic trace of a signed sum of Pauli matrices. One positive-semidefinite trace
inequality turns this into a lower bound, and the bound is attained exactly when some quantum state has Pauli
expectations of equal size on X and zero elsewhere.

The identity and the bound were first posted by B. W. Jonah. Our derivation and formalisation are independent; see
[Credits](#credits).

## Main results (with who did what)

| result | status |
|---|---|
| deg W(5,2) = 63 via Hoggar's SIC (equality case also in Jonah); optimal assignments ↔ Hoggar fiducial projectors (15360 = 120 × 128) | ours (v1.0), Lean |
| deg Q⁺(7,2) = 315: a two-line spectral proof with the flat state √(2/3)(\|+⟩^⊗4 − \|0⟩^⊗4) | first proved by Li–Gupta–Ganesh; our proof in Lean |
| a five-qubit configuration X₄₉₆ with 10880 contexts and degree exactly 480 | ours (v1.0) and Donahue, independently; Lean |
| ρ_N = deg W(2N−1,2)/\|L\| → 1/2 with 0.255·2^{−N/2} ≤ 1/2 − ρ_N ≤ 2^{−N/2} | upper side: Jonah, Donahue; lower side: ours; both in Lean |
| the same two-sided rate for both quadric families Q⁺ and Q⁻ | ours (v2.0), Lean |
| k-qubit barrier: local averaging can never prove more than ρ_k·\|L\| | ours (v2.0), Lean |
| exact maximal four-qubit magic: max Σ_{P≠I}\|⟨P⟩\| = 21 + 16√6, certified by deg W(7,2) = 1575 | ours (v2.0), Lean |
| deg Q⁻(7,2) = 315, deg W(7,2) = 1575, deg Q⁺(9,2) = 6975 | Jonah; Li–Gupta–Ganesh; Lean proof by Ye; checked in our build |
| new bounds Q⁻(9,2) ≥ 6501, W(9,2) ≥ 28791, Q⁺(11,2) ≥ 120923, closed-form upper bounds for all n | ours (v2.0), Lean |
| line–point games: classical value → 5/6 with perfect quantum strategies; noise thresholds | ours (v1.0/v2.0), Lean |
| NP-hardness of the degree, also for induced configurations; exact log-qubit reduction | ours, reductions in Lean |

The full landscape of known values is in [`lean/docs/landscape_table.md`](lean/docs/landscape_table.md). For every
value it records who obtained it first, the method, and how it is verified.

## What is in this repository

```
lean/           Lean 4 + Mathlib project: everything formalised (v1.0 + v2.0 + Ye's backported library)
  PauliContextuality/   our modules (89)        FourQubitMagic/   Z. Ye's library (MIT), backported
  audit/                which theorems are kernel-only and which trust native_decide
  docs/                 results log R1–R36, landscape table of known values
  build_evidence/       full clean build + audit log
table1/         recomputes Table 1 of the cubic-trace note (numpy, a few seconds)
certificates/   independent Python checker for every finite fact of the v1.0 paper (55 checks, about a minute)
code/           v1.0 search and construction scripts
data/           certificate data (JSON)
blueprint/      v1.0 working notes: every result with numbered proof steps
```

## Check the results yourself

```bash
git clone https://github.com/WordsonRobert/pauli_contextuality.git
cd pauli_contextuality
pip install -r requirements.txt
```

### 1. Table 1 of the note (a few seconds)

```bash
cd table1 && python3 recompute_table1.py
```

This rebuilds 13 configurations from two to six qubits. For each it checks the trace identity, the number of
violated contexts and the spectrum of M_g.

### 2. The v1.0 certificate checker (about a minute)

```bash
cd certificates && python3 certify.py
```

### 3. The Lean proofs

You need [elan](https://github.com/leanprover/elan). The toolchain is pinned to Lean `v4.31.0` and Mathlib
`v4.31.0`.

```bash
cd lean
lake exe cache get                                    # prebuilt Mathlib
lake build PauliData PauliContextuality FourQubitMagic
```

The build runs three axiom audits. It fails if any audited theorem uses anything beyond Lean's three standard axioms
(and, where stated, `native_decide` certificates for finite computations).

- Result: 571 theorems audited, 397 kernel-only and 174 also trusting finite computations, 0 failures.
- No `sorry` and no `axiom` anywhere.
- The result-to-theorem map is in [`lean/README.md`](lean/README.md) (v2.0) and
  [`lean/README_v1.md`](lean/README_v1.md) (v1.0).

## What exactly is trusted

- **Lean.** Kernel-only theorems depend on `propext`, `Classical.choice` and `Quot.sound` only. The others also
  trust finite computations evaluated by `native_decide`, such as line counts, witness counts and sign tables. Each
  one is listed with its number of certificates in [`lean/audit/`](lean/audit/).
- **Python.** `certificates/certify.py` and `table1/recompute_table1.py` share no code with the search scripts or
  the Lean data.

## Credits

- **B. W. Jonah:** the trace identity, the spectral bound, its equality case for the polar spaces and quadrics, and the
  values 315, 1575 and 6975.
  - Zenodo [23518323](https://zenodo.org/records/23518323), [23510634](https://zenodo.org/records/23510634) and
    [23538829](https://zenodo.org/records/23538829), October 2026.
- **A. S. Donahue:** the bound and its equality case for arbitrary sets of observables, in Lean, and a degree-480
  five-qubit configuration (github.com/0thernes/hoggar-bound-lab).
- **Z. Li, A. Gupta and V. Ganesh:** deg Q⁺(7,2) = 315, and the four-qubit values (arXiv:2610.26465).
- **Z. Ye:** the Lean library in `lean/FourQubitMagic/`, MIT licence in `lean/FourQubitMagic/LICENSE_Ye_MIT`
  (Zenodo 10.5281/zenodo.25185609).
- **Ma and Zhang:** the tangent-hyperplane section case (Zenodo [24548100](https://zenodo.org/records/24548100)).
- **de Boutray, Holweck, Giorgetti, Masson, Saniga, Muller and Kelleher:** the contextuality degree itself, the
  SAT values for two and three qubits, and the heuristic upper bounds that many of the values above match.

## Citing

Please cite the archive. The DOI below covers all versions and resolves to the latest; to cite one version exactly,
use its own DOI from the table under Versions.

```bibtex
@software{pauli_contextuality,
  author  = {Wordson and A, Savith and Mahibha, C. Jerin},
  title   = {pauli\_contextuality: code, certificates and {Lean} 4 proofs for the contextuality degree of
             multi-qubit {Pauli} configurations},
  year    = {2026},
  version = {2.0},
  doi     = {10.5281/zenodo.24567330},
  url     = {https://github.com/WordsonRobert/pauli_contextuality}
}
```

## License

MIT, see [`LICENSE`](LICENSE). Ye's library in `lean/FourQubitMagic/` keeps its own MIT licence.
