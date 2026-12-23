# Changelog

This file says what each archived version of the repository contains, so that the two releases can be told
apart. Both are on Zenodo under one DOI for all versions, [10.5281/zenodo.24567330](https://doi.org/10.5281/zenodo.24567330), and each release has its own:

| version | DOI |
|---|---|
| v2.0 (23 December 2026) | [10.5281/zenodo.25558766](https://doi.org/10.5281/zenodo.25558766) |
| v1.0 (26 November 2026) | [10.5281/zenodo.24567331](https://doi.org/10.5281/zenodo.24567331) |

---

## v2.0 (23 December 2026)

### What is new

**1. One Lean project for everything (`lean/`).** The v1.0 formalisation is kept unchanged inside it. On top of it
come the follow-up runs R1–R36 and a backport of Zhaoting Ye's four-qubit library.

| | v1.0 | v2.0 |
|---|---|---|
| Lean modules | 48 | 89 in `PauliContextuality/` + 40 in `FourQubitMagic/` (Ye, MIT) + 2 data modules |
| audited headline theorems | 270 (195 kernel-only, 75 with `native_decide`) | 571 (397 kernel-only, 174 with `native_decide`) |
| full build | yes | yes: 8698 jobs, no `sorry`, no `axiom`, 0 audit failures (`lean/build_evidence/`; see its README for the build history) |

The audit lists are in `lean/audit/`. The map from each result to its Lean theorems is in `lean/README.md` for v2.0
and in `lean/README_v1.md` for v1.0.

**2. New results, all in Lean unless marked otherwise.** Full details are in `lean/docs/results_log.md`.

- *Exact four-qubit values in our build.* deg Q⁻(7,2) = 315, deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975 (R24, R25).
  The lower bounds come from Ye's kernel-checked library, which we backported to Lean 4.31. A short bridge proves that
  his encoding of signs agrees with ours. These values were first obtained by Jonah and by Li, Gupta and Ganesh (see
  Credits).
- *New lower bounds.*
  - Q⁻(9,2) ≥ 6501 (was 4873 in v1.0), from the section–square inequality (R1, R4).
  - W(9,2) ≥ 28791 (was 28786), by transfer (R5).
  - Q⁺(11,2) ≥ 120923 (R17, R22).
  - Q⁻ lower bounds on 2–10 qubits (R4).
- *Upper bounds.*
  - Product and bias rules for quadric assignments (R12, R15).
  - Closed-form upper bounds for Q⁺ and Q⁻ on every number of qubits (R16).
  - Explicit bounds Q⁻(11,2) ≤ 131700 (R10), Q⁺(11,2) ≤ 132391 (R18) and W(21,2) ≤ 711394948848 (R11).
- *Rates.* 1/2 − ρ = Θ(2^{−N/2}) with explicit constants, now for W, Q⁻ and Q⁺ (R6, R7, R29).
- *k-qubit barrier.* No fractional packing of k-qubit local witnesses can prove more than ρ_k·|L|, and ρ₄ = 5/17 (R28).
  This explains why doily and section averaging stall.
- *Degrees and magic.*
  - A lower bound on a degree is equivalent to an upper bound on the maximal Pauli ℓ₁ norm (R26).
  - From deg W(7,2) = 1575: max over four-qubit states of Σ_{P≠I}|⟨P⟩| = 21 + 16√6, and some state attains it (R33).
  - On Q⁺(9,2) the same argument gives 45 + 56√2.
- *The constant κ_N = (1/2 − ρ_N)2^{N/2}.* κ₂, κ₃ and κ₄ = 14/17 exactly, a bracket for κ₅, and a proof that κ_N is not
  monotone (R32).
- *Noise.*
  - Thresholds for the line–point games (R30).
  - The Werner-pair winning probability of the W(2n−1,2) game, derived in Lean (R35).
- *Complexity.* An exact reduction deg = OPT from E3-Lin(2) on 3 log₂ n + O(1) qubits (R27, R31, R34). The hardness
  corollaries are paper proofs.

**3. Table 1 of the short note (`table1/`).** `recompute_table1.py` rebuilds every row of Table 1 of the note
*Contextuality degrees of multi-qubit Pauli configurations as cubic traces*. For each configuration it recomputes
the lines and signs, the assignment's violations, the explicit matrix M_g, tr(M_g³) and the spectrum. It checks the
trace identity viol(g) = |L|/2 − tr(M_g³)/(12·2^N) on 13 configurations from two to six qubits, and runs in seconds.

**4. Landscape of known values (`lean/docs/landscape_table.md`).** It lists every known exact value and best bound
with who obtained it first, by which method, and how it is verified.

**5. Search scripts** for the upper-bound witnesses, in `lean/scripts/search/`. They are computed results, not Lean.

### What did not change, and what was removed

- `certificates/`, `code/`, `data/` and `blueprint/` are exactly as in v1.0. The independent Python checker still
  passes all 55 checks.
- Every v1.0 Lean file is still in `lean/`, byte for byte, except three that list modules:
  - `lakefile.lean` adds the `FourQubitMagic` library;
  - `PauliContextuality.lean` imports the new modules;
  - `lean/README.md` is replaced, and the v1.0 version is kept as `lean/README_v1.md`.
- The manuscript (`paper/`) is no longer in the repository. It remains in the `v1.0` tag and in the v1.0 Zenodo
  record.

### Corrections and credit relative to v1.0

The v1.0 paper and README presented some results as new that had been posted shortly before by others. We learned of
this work after 26 November 2026.

- **The trace identity and the spectral lower bound.** In v1.0 these are Theorem 4.1 and Theorem 4.3. They, the
  equality case for the symplectic polar spaces and the quadrics, and the bound 1/2 − ρ_N ≤ 2^{−N/2} were first posted
  by **B. W. Jonah** (Zenodo, 20–21 October 2026). **A. S. Donahue** proved the bound and its equality case for
  arbitrary sets of observables and formalised them in Lean (November 2026). Our contribution is an independent
  derivation and formalisation, together with the consequences listed above.
- **deg Q⁺(7,2) = 315** was first proved by Li, Gupta and Ganesh, which v1.0 already credits.
- **deg Q⁻(7,2) = 315, deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975** were obtained by Jonah and by Li, Gupta and Ganesh
  (arXiv:2610.26465v2). Ye proved the first two in Lean.
- **The tangent-hyperplane case of our section theorem** (degree 4·deg W(2N−3,2), with the values 12 and 252) appears
  in Sec. 2 of a note by Ma and Zhang ([Zenodo 24548100](https://zenodo.org/records/24548100)), posted before v1.0.
  Our general radical-t section theorem, the cone theorem and the quadric sections go further.
- **The five-qubit configuration with degree 480** was also found by Donahue. We have not checked whether the two sets
  are Clifford-equivalent.

---

## v1.0 (26 November 2026)

This is the first public release, archived as [10.5281/zenodo.24567331](https://doi.org/10.5281/zenodo.24567331).

- **Paper:** *Almost half wrong: the contextuality degree of multi-qubit Pauli configurations*, 50 pages, in `paper/`
  (in the `v1.0` tag).
- **Lean 4 + Mathlib formalisation:** 48 modules, 1087 theorems, 270 audited headline theorems (195 kernel-only, 75
  with `native_decide`). Its file and theorem map is now `lean/README_v1.md`.
- **Results:**
  - the trace identity and the spectral bound;
  - ρ_N → 1/2 with 0.255·2^{−N/2} ≤ 1/2 − ρ_N ≤ 2^{−N/2} (N ≥ 7), and strict growth for 3 ≤ N ≤ 11;
  - tightness ⇔ Pauli-flat states, the W(5,2)/Hoggar correspondence, a two-line proof of deg Q⁺(7,2) = 315, and the
    five-qubit configuration X₄₉₆ with degree 480;
  - line–point games with classical value → 5/6;
  - transfer, rigidity and the three-qubit packing barrier;
  - cones and all subspace sections;
  - deg Q⁻(7,2) ≥ 216 by an elementary certificate;
  - NP-hardness for induced configurations, and the density dichotomy.
- **Independent Python checker** (`certificates/`): 37 core checks and 18 asymptotic checks. Search code is in `code/`,
  certificate data in `data/` and the working notes in `blueprint/`.
