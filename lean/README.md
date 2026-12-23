# Almost half wrong — complete Lean 4 project (final, 2026-12-20)

One Lake project with everything proved for the paper "Almost half wrong: the contextuality degree of
multi-qubit Pauli configurations" and the follow-up runs:

| part | what | where |
|---|---|---|
| paper v1.0 | the original formalisation (Zenodo 10.5281/zenodo.24567331): algebra, bounds, spectral method, hardness, games | `PauliContextuality/` (54 original modules), `PauliData/`, map in `README_v1.md` |
| R1–R25 | section–square law, quadric and symplectic bounds, product rule, closed forms, symplectic sections, Ye bridge | `PauliContextuality/Section*.lean`, `YeBridge*.lean`, `AuditSection.lean` |
| Ye library | Zhaoting Ye's four-qubit library (MIT, credited, `FourQubitMagic/LICENSE_Ye_MIT`), backported to v4.31 | `FourQubitMagic/` (see `PORTING_NOTES.md`) |
| R26–R36 | the seven new results (barrier, rates, magic, noise, hardness, constant, Werner value) | `PauliContextuality/{MagicLink,MagicExact,MagicAttain*,Barrier,Rates,Noise,Werner,Constant,Gadget*}.lean`, `AuditSeven.lean` |

## Build

Toolchain `leanprover/lean4:v4.31.0`, Mathlib tag `v4.31.0` (`lean-toolchain`, `lakefile.lean`, `lake-manifest.json`).

    lake exe cache get                                  # prebuilt Mathlib
    lake build PauliData PauliContextuality FourQubitMagic

`lake build` alone builds the default target `PauliContextuality`, which imports everything it needs from
`PauliData` and `FourQubitMagic`. The build runs the three axiom audits (`Audit.lean`, `AuditSection.lean`,
`AuditSeven.lean`) and fails if any audited theorem uses an axiom other than `propext`, `Classical.choice`,
`Quot.sound` (for `#audit_pure`) or those plus `native_decide` certificates (for `#audit_comp`, which prints the
number of certificates). The full clean build log is `build_evidence/build_and_audit_FINAL.log` (earlier partial runs in `build_evidence/history/`).

## Checks done for this release

Full build, 2026-12-20 (project build folder deleted first; only the prebuilt Mathlib kept):
- `lake build PauliData PauliContextuality FourQubitMagic`: **8698 jobs, build completed successfully.** The first
  invocation ran out of memory on one module (`FourQubitMagic.FourQubitCDCerts3`, exit code 137, a resource kill and not
  a proof error); the second invocation rebuilt it and finished with 0 errors. Both runs are in the log; see
  `build_evidence/README.md`.
- No `sorry` anywhere (no "declaration uses 'sorry'" in the log; the word appears only in comments) and no `axiom`
  declarations in any source file.
- Axiom audit: **571 theorems checked, 0 failures.** 397 depend only on `propext`, `Classical.choice`, `Quot.sound`
  (`audit/kernel_only.txt`); 174 also trust `native_decide` certificates (`Lean.ofReduceBool`, compiler trust), each
  listed with its certificate count in `audit/uses_native_decide.txt`. Split by file: Audit.lean (paper v1.0) 270,
  AuditSection.lean (R1–R25) 175, AuditSeven.lean (R26–R35) 126. Full list: `audit/audit_all.txt`.
- One module of Ye's library, `TwoQubitExactMin`, is outside the build (see below); nothing else is left out.
- Notes: `docs/results_log.md` (R1–R36 in detail), `docs/landscape_table.md` / `.tex`, `docs/plan_seven.md`.

## Results → Lean theorems

Paper v1.0 (blueprint labels ALG-, BND-, SPEC-, GEO-, HARD-, GAME-, …): see `README_v1.md` and `THEOREMS.md`.

| R | result | main Lean theorems | file | trust |
|---|---|---|---|---|
| R1 | section–square law (completion bound) for Q⁻(2N+1,2) | `completion` | SectionSquare | kernel |
| R2 | exact line and pair counts | `card_OP_QMs`, `lines_QMs`, `card_Wn` | SectionCount | kernel |
| R3 | cubic lemma, two-coordinate reduction | `cubic_le`, `reduce` | SectionReal | kernel |
| R4 | lower bounds Q⁻ on 2–10 qubits (Q⁻(9,2) ≥ 6501 …) | `QMs2_ge` … `QMs10_ge` | SectionBounds | kernel |
| R5 | transfer to W (W(9,2) ≥ 28791 … W(21,2)) | `W_transfer`, `W5_ge_sq` … `W21_ge_sq` | SectionTransfer | kernel |
| R6, R7 | rate for Q⁻: deg/L ≥ 1/2 − 2^{−n/2} | `QMs_asym`, `QMs_rate`, `QMs_ratio` | SectionAsym, SectionRate | kernel |
| R9 | line/point game value of Q⁻ | `QMs_value_le`, `QMs_value_ge`, `QMs_value_tendsto` | SectionGame | kernel |
| R10 | Q⁻(11,2) ≤ 131700 | `QMs5_le` | SectionUpper | native |
| R11 | W(21,2) ≤ 711394948848 | `W21_le` | SectionW21 | native |
| R12 | product rule for quadrics | `sig_join` | SectionQProd | kernel |
| R13, R14 | Q⁻, Q⁺ upper bounds on 6–11 qubits | `QMs6_le` … `QMs10_le`, `QPs6_le` … `QPs11_le` | SectionQProdMain, SectionQPlus | native |
| R15, R16 | bias rule; closed-form upper bounds for every n | `xi_join`, `famQP`, `famQM`, `QPs*_le_fam`, `QMs*_le_fam` | SectionQFamily | kernel rule, native block data |
| R17 | Q⁺ lower bound via symplectic sections | `deg_sec_ge`, `QPs_sec_bound`, `QPs5_ge_of_W7` | SectionQSec | kernel (instances native) |
| R18 | Q⁺(11,2) ≤ 132391 | `QPs6_le_wit`, `QPs6_bounds` | SectionDirect | native |
| R22 | symplectic-section bound for every n | `QPs_sec_gen` | SectionQSecGen | kernel |
| R24 | deg W(7,2) = 1575, deg Q⁺(9,2) = 6975 | `W7_eq_1575`, `QPs5_eq_6975` | YeBridge (+ FourQubitMagic) | native sign table |
| R25 | deg Q⁻(7,2) = 315 | `Qminus7_eq_315`, `QMs3_eq_315` | YeBridgeQm | native |
| R26 | degree ⇔ maximal magic; Σ|⟨P⟩| ≤ 21+16√6 (4 qubits), ≤ 45+56√2 on Q⁺(9,2) | `magic_of_deg`, `deg_of_magic`, `stabnorm_W4_le`, `stabnorm_QP9_le` | MagicLink, MagicExact | general: kernel; values: native |
| R27 | XOR gadget: OPT unchanged | `gad_opt` | GadgetLog | kernel |
| R28 | k-qubit barrier; ρ₄ = 5/17 | `k_qubit_barrier`, `rho4_eq` | Barrier | kernel / native |
| R29 | two-sided rate 1/2 − ρ = Θ(2^{−n/2}) for W, Q⁻, Q⁺ | `rate_three`, `QPs_ratio_ge` | Rates | kernel |
| R30 | noise thresholds; W(7,2) exact; parity test | `certifies_iff`, `certifies_W`, `threshold_W4`, `parity_noise` | Noise | kernel / native |
| R31 | realisation theorem | `deg_realize`, `deg_PsiG` | GadgetReal | kernel |
| R32 | κ_N: exact κ₂, κ₃, κ₄; non-monotone; κ₅ bracket; magic sandwich | `kappa2_eq`, `kappa3_eq`, `kappa4_eq'`, `kappa_not_mono`, `kappa5_bracket`, `kappa_le_of_magic`, `kappa_ge_of_state` | Constant | mixed |
| R33 | maximal magic attained (21+16√6, 45+56√2) | `stabnorm_W4_attained`, `stabnorm_QP9_attained` | MagicAttain, MagicAttain9 | native |
| R34 | log-qubit reduction: deg = OPT on 3 log₂ n + O(1) qubits | `log_qubit_reduction` (+ `wT_structure`, `exists_zeta`, `gad_weight_three`) | GadgetEmbed, GadgetStruct, GadgetCount, GadgetSep | 2 native gadget checks |
| R35 | Werner-pair value 1/2 + ((4F)ⁿ−1)/(2(4ⁿ−1)) from the measurements | `werner_value`, `twisted_win`, `werner_corr` | Werner | kernel |

"native" means the proof also trusts `native_decide` certificates (`Lean.ofReduceBool`, compiler trust) for finite
computations; the exact count for each theorem is printed by the audit and listed in `audit/`.

## What is NOT formalised

- **Item 7 (convergence of κ_N = (1/2 − ρ_N)2^{N/2}).** Open. Proved: κ₂, κ₃, κ₄ exactly, 0.78 ≤ κ₅ ≤ 0.956,
  non-monotonicity, limsup ≤ 1, liminf ≥ 0.255. The bound liminf ≥ (2/π)^{3/2} ≈ 0.508 is a paper proof only.
- **Complexity corollaries of item 6.** The reduction itself is in Lean (`log_qubit_reduction`); the consequences
  (NP-hardness of approximation within every constant, quasi-NP-hardness within 2^{log^{1−ε} n}, W[1]-hardness,
  polynomial density) follow from known hardness of Min-3-Lin(2)/Nearest Codeword/MLD and are paper-level.
- **Werner states, Bell-basis step.** n Werner pairs are written as the Bell-basis mixture of (P_c ⊗ 1)|Φ⟩ with
  weights Π(F or (1−F)/3); that this equals the n-fold tensor power of single-pair Werner states is standard and not
  proved here.
- **Computed-only results** (not Lean): R8 (observation), R19–R21, R23 (searches and witness checks), R36 (κ₅/κ₆
  searches: W(9,2) tabu runs all stop at 31479; no new bounds).
- **Ye's `TwoQubitExactMin`** (his two-qubit minimisation) has one unsolved goal on Lean 4.31; it is unused here and is
  kept outside the build in `unported/`.
- **Open values.** Q⁻(9,2) ∈ [6501, 7087], W(9,2) ∈ [28791, 31479], Q⁺(11,2) ∈ [120923, 132391], etc. (see
  `landscape_table.md`); only the proved bounds are in Lean.

Credits: Ye's library is MIT-licensed, all its mathematics is Ye's; values first obtained by others are credited in
`landscape_table.md` (Jonah; Li, Gupta, Ganesh; Muller et al.; de Boutray et al.; Bodor et al.).
