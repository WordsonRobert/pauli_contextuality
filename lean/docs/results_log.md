# Results log — section–square run (2026-12-17)

Lean work: `/mnt/project-files/pauli/work/lean` (copy of repo `lean/` plus new modules; repo itself untouched).
Toolchain Lean 4.31.0 + Mathlib (same as repo). Full `lake build` of the extended project: OK, and the new
`AuditSection.lean` prints `OK … (native certificates: 0)` for every theorem marked kernel-only below, and the
number of native_decide certificates for the others (latest build log: `work/lean/build_audit_log.txt`).
"Kernel-only" = axioms `propext, Classical.choice, Quot.sound` only (no `native_decide`, no `sorry`).
Notation: Q⁻(2N+1,2) lives on n = N+1 qubits; d = 2^N; L = #lines, V = #violated lines.

## R1. Section–square law (completion bound) for Q⁻(2N+1,2), all N ≥ 1 — Lean, kernel-only
For every assignment s of Q⁻(2N+1,2) there are reals μ₁..μ_d and i ≠ j with Σμ = 0, Σμ² = d(4^N − 1) and
  d(6L − 12V) ≤ Σμ³ + 3d(μ_i + μ_j)|B|,   B = {w ∈ F₂^{2N} : q₊(w) = 1}, 2|B| = 4^N − 2^N.
(μ = spectrum of the W(2N−1,2) operator on the section a^⊥ ∩ Q⁻, a = Z₁; the outside points give an
antisymmetric complex matrix C, and Re tr(M C†C) ≤ (μ_i+μ_j)/2 · tr(C†C).)
Files: `AntisymSpectral.lean` (`antisym_mulVec_sq`, `pair_bound`), `SectionSquare.lean` (`trace_cube_split`,
`trace_H_cube`, `trace_O_part`, `Cm_antisym`, `trace_CC`, **`completion`**).
Status: new proof. The law was stated by B. Jonah (Aqora preprint, 2026-10-20) and checked numerically by us
earlier; this is the first proof we know of, and it is machine-checked.

## R2. Exact counts — Lean, kernel-only (`SectionCount.lean`)
`two_mul_card_Bs`, `card_OP_QMs`, `lines_QMs` (12 L(Q⁻) = (4^N−1)(4^N−4) + 12 b(b−1)), `lines_QMs_eq`, `card_Wn`.
Closed form: L(Q⁻(2N+1,2)) = (d²−1)(2d+1)(d−2)/6.

## R3. Cubic lemma and two-coordinate reduction — Lean, kernel-only (`SectionReal.lean`)
`cubic_le` (centred w on m coords, Σw² = T, mY² = (m−1)T, Y ≥ 0 ⇒ (m−1)Σw³ ≤ (m−2)TY), `reduce`.

## R4. Unconditional lower bounds for elliptic quadrics — Lean, kernel-only (`SectionBounds.lean`)
| theorem | statement | previous |
|---|---|---|
| `QMs2_ge` | deg Q⁻(5,2) ≥ 9 | 9 is the known exact value (repo `Qm5_le_9`); the method is tight here |
| `QMs3_ge` | deg Q⁻(7,2) ≥ **291** | 216 (our paper, Lean); 315 claimed exact by Jonah and Li–Gupta–Ganesh v2 (unrefereed) |
| `QMs4_ge` | deg Q⁻(9,2) ≥ **6501** | 4873 (our paper); 5775 (LGG v2). Upper: 7087 (repo) |
| `QMs5_ge` | deg Q⁻(11,2) ≥ **125624** | 97787 (LGG v2) |
| `QMs6_ge` | deg Q⁻(13,2) ≥ **2252409** | — |
| `QMs7_ge` | deg Q⁻(15,2) ≥ **38715475** | — |
| `QMs8_ge` | deg Q⁻(17,2) ≥ **648897192** | — |
| `QMs9_ge` | deg Q⁻(19,2) ≥ **10706922704** | — |
| `QMs10_ge` | deg Q⁻(21,2) ≥ **174902281361** | — |
Proof: R1 + R2 + R3, then the two-variable cubic G(s,Y) = αs³ + βs − γsY² + κY³ is bounded by cases.
The numbers are the exact optimum of the relaxation (rounded up), so **these are the best bounds the
section–square inequality can give**; anything better needs a new ingredient.
Generator: `scripts/gen_section_bounds.py`.

## R5. Transfer to symplectic polar spaces — Lean, kernel-only (`SectionTransfer.lean`)
deg W/|L(W)| ≥ deg Q⁻/|L(Q⁻)| (Q⁻(2N+1,2) ⊆ W(2N+1,2), repo `rho_max`). Theorems `W{2N+1}_ge_sq`
(named `_sq` to avoid the repo's `Spectral.W11_ge` …):
| theorem | ours | paper table (spectral, certificate) | repo Lean (`Chain.lean`, `GeoBounds.lean`) |
|---|---|---|---|
| `W5_ge_sq` | 63 | 63 (exact) | 63 |
| `W7_ge_sq` | **1455** | 1451 | 1451 |
| `W9_ge_sq` | **28791** | 28786 | 28786 |
| `W11_ge_sq` | 527621 | 527621 | 527310 |
| `W13_ge_sq` | **9227612** | 9227609 | 9227009 |
| `W15_ge_sq` | **156705495** | 156705492 | 156700263 |
| `W17_ge_sq` | **2610917049** | 2610917046 | 2610897506 |
| `W19_ge_sq` | **42953654613** | 42953654609 | 42953569015 |
| `W21_ge_sq` | **700635949014** | 700635949010 | 700635858598 |
Honest size of the gain: +3 to +5 over the ideal spectral value. The useful side effect: every row of the
paper's Table (tab:rho) lower-bound column is now a Lean theorem (the caption "every row is a Lean theorem" was
not true for N = 6–11 before; the repo had the weaker Chain.lean values).

## R6. All-N crude rate — Lean, kernel-only (`SectionAsym.lean`, `QMs_asym`)
100 (L − 2·deg Q⁻)² ≤ 28 · 128^N for all N ≥ 1. Superseded by R7.

## R7. **Sharp rate: the elliptic quadric meets the full-space floor** — Lean, kernel-only
(`SectionRate.lean`: `caseA`, `caseBC`, `Gform`, `Gbound`; `SectionRateMain.lean`: `QMs_rate_ge3`,
**`QMs_rate`**, **`QMs_ratio`**)
For every N ≥ 1:  2^N (L − 2 deg)² ≤ 2 L², i.e. on n = N+1 qubits
  deg Q⁻(2n−1,2) / |L| ≥ 1/2 − 1/√(2^n),
exactly the bound the paper proves for the whole space W(2n−1,2) (`Spectral.W_lower`).
Before: the spectral bound gives 1/2 − ρ(Q⁻) ≤ √2·2^{−n/2} asymptotically (e.g. it gives 145 for Q⁻(7,2), 4873
for Q⁻(9,2)); the constant is now 1.
Proof idea: the relaxation of R1 is maximised in closed form. With m = d − 2,
α = −1/2 − 3/(2m) − 1/m², β = 3Q/2 + c: in the main case G ≤ h(s) = αs³ + βs and
4β³ − 27(−α)h(s)²·… = (β − 3w)²(4β − 3w) with w = −αs² (`caseA`); then
72 d L²·27(m+1)(m+2)/2 − 4β³m² = 27 m²(m+1)³(m+2)²(2m+5)²(3m+8)/2 ≥ 0. The other cases have large slack.
The constant 1 cannot be improved from the section–square inequality alone: (1/2 − ρ)·2^{n/2} for the exact
relaxation optimum is 0.849, 0.913, 0.955, 0.977, 0.988, 0.994, 0.997, 0.9985, 0.9993 for N = 2..10, → 1.

## R8. Open problem 7 of the paper is already answered (paper-only observation)
Open problem 7 asks to show 1/2 − ρ(Q±) = Ω(2^{−N/2}). The paper's own Theorem "measure and assign" (i) holds for
every configuration of N-qubit Paulis, quadrics included, so it gives exactly this (constant (2/π)^{3/2} ≈ 0.508
asymptotically). The sentence "We do not have a matching upper rate for quadrics" in the Quadrics subsection
predates that theorem. With R7: for Q⁻ on n qubits, 0.508 ≲ (1/2 − ρ)·2^{n/2} ≤ 1 — the same window as for W.
(The Kendall theorem is paper-only; only the ≤ 1 side is in Lean.) For Q⁺ the upper constant stays √2 (spectral).

## R9. Direct application: the line/point game of Q⁻ — Lean, kernel-only (`SectionGame.lean`)
`QMs_value_le`: for N ≥ 2 the classical value of the line/point linear-system game of Q⁻(2N+1,2) (n = N+1 qubits)
is ≤ 5/6 + 1/(3·√(2^n)), while the Pauli operator solution (`Spectral.operator_solution`) wins every round; so the
quantum–classical gap is ≥ 1/6 − 1/(3·√(2^n)). `QMs_value_ge`: ω_c ≥ 5/6. `QMs_rho_tendsto`: deg/|L| → 1/2.
`QMs_value_tendsto`: ω_c → 5/6. Before: only the W game had these (`Game.W_value_le`, `W_value_tendsto`); the
spectral method alone would give 5/6 + √2/(3·√(2^n)) for Q⁻. New.
Also checked: the general spectral bound `spectral_lower` equals the plain third-moment bound
(Σμ = 0, Σμ² = d|X| over d eigenvalues) for every induced configuration, so any gain has to come from extra
structure, as the section split gives for Q⁻.

## R10. Q⁻(11,2) ≤ 131700 — Lean, native_decide (`SectionUpper.lean`, `QMs5_le`)
Explicit 2015-point assignment (product of the optimal W(5,2) pattern τ₃ on an elliptic 3-qubit block and on a
hyperbolic 3-qubit block). With `SectionBounds.QMs5_ge` this is the first two-sided bracket
**125624 ≤ deg Q⁻(11,2) ≤ 131700** (ratio to |L| = 332475: 0.3778 to 0.3961). The paper had no upper value for Q⁻
on 6 qubits. Same value also proved through the product rule, `SectionQProdMain.QMs5_le_prod` (cheaper check).
New.

## R11. W(21,2) ≤ 711394948848 — Lean, native_decide only in the 64/256-point witnesses (`SectionW21.lean`, `W21_le`)
Product witness τ₄⊗τ₄⊗τ₃ via `Tensor.tau_mul`, as the repo does for N = 10. Fills the "--" upper entry of the paper's
tab:rho for N = 11. With `W21_ge_sq`: 700635949014 ≤ deg W(21,2) ≤ 711394948848, ρ₁₁ ∈ [0.47792, 0.48527]. New.

## R12. **Product rule for quadrics** — Lean, kernel-only (`SectionQProd.lean`, `sig_join`)
For a quadratic form q (q(a+b) = q(a)+q(b)+ω(a,b)) and an assignment s, set σ(s,q) = 1 + 3|X_q| + 6|L_q| − 12|V_q(s)|,
where X_q is the nonzero singular points of q (so σ is the normalized trace of S³, S = Σ_{q(a)=0} (−1)^{s(a)} P_a).
Then for q = q₁ ⊕ q₂ and s = s₁ ⊗ s₂ on the joined qubits:
  3·σ(s,q) = 3·σ₁σ₂ + (τ₁ − σ₁)(τ₂ − σ₂),   τ = the W-statistic of `Tensor.tauW`.
Key facts proved on the way: tr T³ = tr S²T = 0 for T = the non-singular half (`trace_T3`, `trace_SST`), and
tr S³ = 2^N σ (`trace_S3`). This is the quadric analogue of the repo's W rule τ(s₁⊗s₂) = τ₁τ₂, and it turns any good
assignments on small blocks into exact violation counts on every quadric built from them. New.

## R13. Q⁻ upper bounds on 6 to 11 qubits — Lean (`SectionQProdMain.lean`); block data by native_decide
Elliptic form = q⁻ on the first block ⊕ q⁺ on the rest (`qjoin_qmi`), blocks e₃, h₃, e₄, h₄ with τ₃ / τ₄:
σ(e₃) = 244, σ(h₃) = 484, σ(e₄) = 3004, σ(h₄) = 4732 (64- and 256-point checks); the rest is kernel.
| qubits | split | lower (Lean, R4) | upper (Lean, new) | ratio of upper to |L| |
|---|---|---|---|---|
| 6 | e3+h3 | 125624 | 131700 | 0.3961 |
| 7 | e4+h3 | 2252409 | 2353708 (`QMs6_le`) | 0.4312 |
| 8 | e4+h4 | 38715475 | 40204500 (`QMs7_le`) | 0.4547 |
| 9 | e3+h3+h3 | 648897192 | 663593296 (`QMs8_le`) | 0.4663 |
| 10 | e4+h3+h3 | 10706922704 | 10910313456 (`QMs9_le`) | 0.4777 |
| 11 | e4+h4+h3 | 174902281361 | 177594267088 (`QMs10_le`) | 0.4853 |
None of these upper values was known (the paper gives Q⁻ values only up to 5 qubits). The gap between the two Lean
bounds is 2.3% to 4.8% of the lower bound. Coordinate descent on the blocks (optgood.py) found no better block
assignments for any of these splits. Restricting the paper's W(11,2) assignment τ₃⊗τ₃ to Q⁻(11,2) gives exactly 131700
again, so the product rule reproduces it.

## R14. Q⁺ upper bounds on 6 to 11 qubits — Lean (`SectionQPlus.lean`); block data by native_decide
The quadric product rule (R12) gives σ for q⁺ ⊕ q⁺, but Q⁺ also needs its line count, which the repo has only
for Q⁻. Two new kernel-only lemmas supply it:
- `Np_join`: pair counts Np q u v w = #{(a,b) : q a = u, q b = v, ω(a,b) = w} convolve under ⊕:
  Np(q₁ ⊕ q₂) u v w = Σ_{u',v',w'} Np q₁ u' v' w' · Np q₂ (u+u') (v+v') (w+w').
- `card_OP_quad`: for any quadratic form, |OP(X_q)| + 3·#{q = 0} = Np q 0 0 0 + 2 (so 6L = Np₀₀₀ + 2 − 3n₀).
Generic finisher `deg_Xq_le_of`: 12·V = 1 + 3(n₀ − 1) + (Np₀₀₀ + 2 − 3n₀) − σ ⇒ deg ≤ V.
Blocks h₃ = (q⁺ on 3 qubits, τ₃), h₄ = (q⁺ on 4 qubits, τ₄); pair-count tables (64/256-point checks):
h₃ Np = 736, 560, 448, 560, 448, 560, 448, 336; h₄ Np = 9856, 8640, 7680, 8640, 7680, 8640, 7680, 6720
(order (u,v,w) = 000, 001, 010, 011, 100, 101, 110, 111).
| qubits | split | lines L | upper (Lean, new) | theorem | ratio to L |
|---|---|---|---|---|---|
| 6 | h3+h3 | 365211 | 144004 | `QPs6_le` | 0.3943 |
| 7 | h4+h3 | 5720715 | 2455404 | `QPs7_le` | 0.4292 |
| 8 | h4+h4 | 90516075 | 41016340 | `QPs8_le` | 0.4531 |
| 9 | h3+h3+h3 | 1440000555 | 671149584 | `QPs9_le` | 0.4661 |
| 10 | h3+h3+h4 | 22973426091 | 10971429616 | `QPs10_le` | 0.4776 |
| 11 | h4+h4+h3 | 367040047275 | 178082843856 | `QPs11_le` | 0.4852 |
The paper gives no Q⁺ values beyond 5 qubits, so all six are new. No matching lower bounds beyond the spectral one:
the section–square argument gives no gain for Q⁺ (see Negative / checked). Line counts L were cross-checked in Python
against Np₀₀₀ + 2 − 3n₀ = 6L for every row. Audit: Np_join, card_OP_quad, qjoin_qplus, deg_Xq_le_of, sig_join_qplus
kernel-only; QPsN_le use 7 or 14 native certificates (the block tables). Full build + audit log: build_audit_log.txt.

## R15. New 4-qubit blocks and the bias rule — Lean (`SectionQFamily.lean`)
- Weighted annealing over 4-qubit assignments with τ fixed at the maximum 13996 (scripts/search/blk/saw.c) found two
  new blocks: `qhi` (σ on q⁺ = 6076) and `qlo` (σ on q⁺ = 4156); the old block τ₄ has σ(h₄) = 4732.
  `tau_qhi`, `tau_qlo`: both violate 1575 lines of W(7,2) (optimal, matches the known value).
  `qhi` also violates exactly 315 lines of Q⁺(7,2), so **one assignment is optimal for W(7,2) and Q⁺(7,2) at once**
  (new observation; 256-point native checks `sig_hhi`, `sig_hlo`).
- **Bias rule** `xi_join` (kernel-only): with ξ = 4σ − τ, the join satisfies 3·ξ(q₁ ⊕ q₂, s₁ ⊗ s₂) = ξ₁·ξ₂.
  (Equivalent to R12 + τ multiplicative, but it decouples: V = (P − τ/4 − ξ/4)/12, so τ is maximized first and the sign
  of ξ decides which blocks to use: elliptic blocks have ξ < 0 at max τ, hyperbolic ones ξ > 0.)
  Block values: ξ(h₃) = 612, ξ(e₃) = −348, ξ(qhi) = 10308, ξ(h₄) = 4932, ξ(qlo) = 2628, ξ(e₄) = −1980.
  So Q⁺ wants the largest ξ (all hyperbolic, `qhi`), and Q⁻ wants an odd number of elliptic blocks and small ξ.
- Closed-form pair counts `npC_join` (kernel-only): 8·Np(q) u v w = 16ⁿ + ε·8ⁿ·s₁(u,v,w) + 4ⁿ·s₂(u,v,w) with ε = +1
  (hyperbolic) or −1 (elliptic), and ε multiplies under ⊕. The four base tables are 64/256-point native checks.
- Quadric type: `HasC`, `hasC_qjoin`, `deg_Xq_type` (kernel-only) say the degree of X_q depends only on whether q is
  hyperbolic or elliptic (via `deg_secQ_shift` from QuadType). This is what makes e₃ ⊕ e₃ ⊕ e₃ usable for Q⁻,
  closing the gap noted under "Computed only" in the previous version of this log.

## R16. **Closed-form upper bounds for Q⁺ and Q⁻ for every number of qubits** — Lean (`SectionQFamily.lean`)
Family theorem `fam_deg`: start from any base (q, s) and add k copies of a 3-qubit block (h₃ or e₃ with τ₃); then
96·deg ≤ 16ⁿ + 3ε8ⁿ + 4·4ⁿ − 2τ₀·1324ᵏ − 2ξ₀·rᵏ with r = 204 (h₃) or −116 (e₃). `famQP`, `famQM` transport this to
the standard quadrics QPs n and QMs M. Nine corollaries (each a 6- to 18-certificate native check of the base and
block tables; the algebra is kernel):
| theorem | qubits n | bound: 96·deg ≤ |
|---|---|---|
| `QPs_fam3 k` | 3k+3 | 16ⁿ + 3·8ⁿ + 4·4ⁿ − 2·1324^(k+1) − 6·204^(k+1) |
| `QPs_fam4 k` | 3k+4 | 16ⁿ + 3·8ⁿ + 4·4ⁿ − 27992·1324ᵏ − 20616·204ᵏ |
| `QPs_fam8 k` | 3k+8 | 16ⁿ + 3·8ⁿ + 4·4ⁿ − 391776032·1324ᵏ − 70836576·204ᵏ |
| `QMs_fam1 j` | 6j+3 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 2648·1752976ʲ + 696·13456ʲ |
| `QMs_fam2 j` | 6j+6 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 3505952·1752976ʲ + 141984·13456ʲ |
| `QMs_fam3 j` | 6j+4 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 27992·1752976ʲ + 3960·13456ʲ |
| `QMs_fam4 j` | 6j+7 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 37061408·1752976ʲ + 609696·13456ʲ |
| `QMs_fam5 j` | 6j+8 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 391776032·1752976ʲ + 3468960·13456ʲ |
| `QMs_fam6 j` | 6j+11 | 16ⁿ − 3·8ⁿ + 4·4ⁿ − 518711466368·1752976ʲ + 303177600·13456ʲ |
(Q⁻ on n qubits is QMs (n−1); the six Q⁻ residues cover every n ≥ 3 except n = 5, which R10 covers; Q⁺ covers n ≥ 3.)
Bases: Q⁺ — h₃, qhi, qhi ⊕ qhi; Q⁻ — e₃, h₃, e₄, qlo, e₄ ⊕ qlo, e₄ ⊕ e₄, each followed by h₃/e₃ blocks.
Concrete values (`QMs*_le_fam`, `QPs*_le_fam`, all in the axiom audit):
| qubits | Q⁻ upper (new) | old (R13) | Q⁻ lower (R4) | ratio | Q⁺ upper (new) | old (R14) | ratio |
|---|---|---|---|---|---|---|---|
| 6 | 131700 | 131700 | 125624 | 0.3961 | 144004 | 144004 | 0.3943 |
| 7 | 2351644 | 2353708 | 2252409 | 0.4308 | 2432556 | 2455404 | 0.4252 |
| 8 | 40172820 | 40204500 | 38715475 | 0.4543 | 40447380 | 41016340 | 0.4469 |
| 9 | 663389136 | 663593296 | 648897192 | 0.4661 | 671149584 | 671149584 | 0.4661 |
| 10 | 10909151856 | 10910313456 | 10706922704 | 0.4777 | 10966768624 | 10971429616 | 0.4774 |
| 11 | 177583590928 | 177594267088 | 174902281361 | 0.4852 | 177966776016 | 178082843856 | 0.4849 |
| 12 | 2865884856384 | — | — | 0.4891 | 2870051679040 | — | 0.4891 |
| 13 | 46218657017536 | — | — | 0.4928 | 46251108141504 | — | 0.4928 |
| 14 | 743309100718656 | — | — | 0.4952 | 743552784737344 | — | 0.4952 |
Ratio = upper / number of lines L (L = (Np₀₀₀ + 2 − 3n₀)/6, checked in Python). All values new (nothing published
beyond 5 qubits). Asymptotics: the deficit 1/2 − deg/L of these products is about τ₀·1324^(n/3)/16ⁿ ≈ c·0.686ⁿ,
which decays faster than 2^(−n/2) ≈ 0.707ⁿ. So for large n the paper's measure-and-assign theorem (deficit ≈ 0.508·
2^(−n/2), paper-only, probabilistic) is better; on these tables the products are still better (n = 14: deficit
0.0048 vs 0.508·2⁻⁷ = 0.0040), with a crossover estimated near n ≈ 20. Per qubit, 3-qubit blocks are the best
blocks we know: τ_m^(1/m) = 10.98 (m = 3), 10.88 (m = 4), 10.80 (m = 5), 10 (m = 1, 2), against the ceiling
16/√2 = 11.31 implied by R7.
Audit: xi_join, isQForm_qjoin, npC_conv, npC_join, hasC_qjoin, deg_Xq_type, deg_Xq_le_np, fam_type kernel-only;
fam_data/fam_deg/famQP/famQM use 2 certificates (the block τ₃ = 1324); corollaries 6 to 18. Full build EXIT 0.
Zip: zips/lean_section_square_1943.zip.

## R17. **A new lower bound for the hyperbolic quadric: sections are symplectic spaces** — Lean (`SectionQSec.lean`)
Statement. For n ≥ 3, deg Q⁺(2n−1,2) ≥ (2ⁿ−1)/(2ⁿ⁻²−1) · deg W(2n−3,2).
Proof (paper, every n). For a point x with q⁺(x) = 1 (a nonsingular point), x^⊥ ∩ Q⁺(n) is a parabolic section
isomorphic, with its lines and signs, to the symplectic space W(n−1): for x = Y on the last qubit the map
a ↦ a ⊗ Y^{q(a)} is a line- and sign-preserving bijection; any other nonsingular x is reached by reflections
v ↦ v + ω(v,w)w with q⁺(w) = 1, which preserve q⁺ and change signs by a coboundary. Every line of Q⁺(n) lies in
exactly c = 2^{2n−3} − 2^{n−1} such sections and there are 2^{2n−1} − 2^{n−1} nonsingular points, so averaging an
optimal assignment over the sections (`uniform_cover`) gives the bound.
Lean status.
- General theorem `QPs_sec_bound`: kernel-only, for every N, with the coverage number and the transitivity of
  reflections as hypotheses (lift `liftY`, `deg_liftY`, `deg_sec_y0`, reflections `isOrth_refl`, `orth_trans`,
  `deg_sec_ge`).
- n = 4: coverage 24, transitivity and 120 nonsingular points by native_decide; `QPs4_ge_sec`: deg Q⁺(7,2) ≥ 315,
  and `QPs4_eq`: deg Q⁺(7,2) = 315 with the upper bound from the block family (`QPs_fam4 0`). The repo already had
  315 (`Qplus7_eq_315`, spectral + witness); this is a second, structural proof.
- n = 5: coverage 112, transitivity and 496 nonsingular points by native_decide; `QPs5_sec`:
  496·deg W(7,2) ≤ 112·deg Q⁺(9,2); `QPs5_ge_sec`: **deg Q⁺(9,2) ≥ 6444** (repo: 6426 by the spectral bound,
  `Qp9_ge_6426`); `QPs5_ge_of_W7`: if deg W(7,2) ≥ 1575 then deg Q⁺(9,2) ≥ 6975, which meets the upper bound
  6975 (`Qp9_le_6975`). So the value 6975 claimed by others for Q⁺(9,2) follows from their value 1575 for W(7,2).
- n = 6: point count 992, transitivity and 2016 nonsingular points by native_decide; line coverage 480 by
  `cov_of_pt`; `QPs6_sec`: 2016·deg W(9,2) ≤ 480·deg Q⁺(11,2); `QPs6_ge_sec`: **deg Q⁺(11,2) ≥ 120923**. With
  `QPs6_le_fam` (R16) both sides of 120923 ≤ deg Q⁺(11,2) ≤ 144004 are in Lean.
- Line coverage is reduced to a point count by `card_joint` / `cov_of_pt` (kernel-only): if every singular point
  is orthogonal to E nonsingular points and there are T of them, every line lies in c sections with 2c + T = 3E.
- Computer checks (Python, /tmp/sec): coverage numbers 4, 24, 112 for n = 3, 4, 5; lifted lines and signs match;
  reflections change signs by a coboundary; reflections are transitive on nonsingular points (n = 3, 4, 5).
New/beats. New. Tight at n = 3 (7·3 = 21) and n = 4 (5·63 = 315); at n = 5 it gives 6975 exactly when
deg W(7,2) = 1575. First lower bounds for Q⁺ on 6+ qubits better than the spectral bound in the numbers below:
| qubits | bound from W lower (R5 / transfers) | value |
|---|---|---|
| 5 (Q⁺(9,2)) | 31/7 · 1455 | 6444 (Lean) |
| 6 (Q⁺(11,2)) | 63/15 · 28791 | 120923 (Lean) |
| 7 | 127/31 · deg W(11,2) lower | 2161545 |
| 8 | 255/63 · ... | 37349859 |
| 9 | 511/127 · ... | 630523685 |
| 10 | 1023/255 · ... | 10474384868 |
| 11 | 2047/511 · ... | 172066792550 |
| 12 | 4095/1023 · ... | 2804598446933 |
With R16's upper values, Q⁺(11,2) is now in [120923, 144004]. The same idea for Q⁻ (sections of Q⁻ by nonsingular
points, ratio (2ⁿ+1)/(2ⁿ⁻²+1)) gives nothing new (n = 4: 215 < 291). Asymptotic constant unchanged (√2-type).
Conjecture (supported by n = 3, 4 and by the claimed n = 5 values): deg Q⁺(2n−1,2) = (2ⁿ−1)/(2ⁿ⁻²−1)·deg W(2n−3,2).

## R18. **deg Q⁺(11,2) ≤ 132391** (was 144004) — Lean (`SectionDirect.lean`, `QPs6_le_wit`, `QPs6_bounds`); 1 native certificate
An explicit assignment of Q⁺(11,2) (2079 points, 365211 lines), found by plain simulated annealing from random starts
(/tmp/sa/sa.c, 3 of 9 runs reach it), violates 132391 lines. Checked three ways: `Qp11_witness` (native_decide over
ordered commuting pairs, 6·132391), the repository checker's own `geometry`/`violations` (certify.py), and the C
counter. With R17: **120923 ≤ deg Q⁺(11,2) ≤ 132391** in one Lean statement (`QPs6_bounds`); the gap drops from 16%
to 8.7%. Ratio deg/L = 0.3625 (Q⁻(11,2) upper ratio is 0.3961, so the hyperbolic quadric is again the "most
classical" one, as on 4 and 5 qubits). Witness file: work/witnesses/witness_Qp11_2.txt (certify.py point order).
Structure (computed only): its 2016 symplectic sections (R17) are copies of W(9,2) violating **31479 (1568 sections)
or 31671 (448 sections)**; no section beats the best known W(9,2) value 31479. Since 480·deg Q⁺(11,2) =
Σ_sections ≥ 2016·deg W(9,2), any Q⁺(11,2) assignment is a source of W(9,2) assignments; equality in R17 would
need every section optimal.

## R19. Sections of the 6975 witness and the exactness conjecture at n = 6 — computed only
- All 496 sections of the repository's Q⁺(9,2) witness (6975) violate exactly 1575 lines: the witness is optimal on
  every section at once, which is exactly the equality case of R17 at n = 5 (if deg W(7,2) = 1575).
- At n = 6 the ratio is 63/15 = 21/5, so equality deg Q⁺(11,2) = (21/5)·deg W(9,2) forces 5 | deg W(9,2). With the
  best known W(9,2) value 31479 (not divisible by 5) the conjecture in its exact form would fail at n = 6; the
  natural corrected form is deg Q⁺(11,2) = ⌈(21/5)·deg W(9,2)⌉, i.e. 132212 if deg W(9,2) = 31479. Our witness
  (132391) is 179 above that value; the conditional lower bound 132212 is not proved (it needs W(9,2) = 31479).
- So the conjecture as written can only hold at n = 6 if the true W(9,2) value is a multiple of 5 in
  [28791, 31479] — i.e. at most 31475, an improvement over every known W(9,2) assignment. Either outcome is new.

## R20. **Q⁺(13,2) upper bound below the block family** — computed only (witness checked by two counters)
Q⁺(13,2) (7 qubits): 8255 points, 5720715 lines. Annealing from random starts gives **2336823** (R16 family:
2432556). With R17 (paper, n = 7): 2161545 ≤ deg Q⁺(13,2) ≤ 2336823 (gap 12.5% → 8.1%). Not in Lean (the
8255-point native check is heavy; may be added later).

## R21. Negative results of this run (Q⁻ gaps, W gaps) — computed only
- Symmetric (Clifford-orbit) quotient searches with CP-SAT: Q⁻(9,2) orders 33/17/11/15 give 7700/8058/7524/7875;
  W(9,2) orders 11/31/33 give 33264/33015/34001. All worse than 7087 and 31479.
- Plain annealing, longer schedules (this run): Q⁻(9,2) reaches 7087 again (never lower); W(9,2) 32183;
  Q⁻(11,2) 135103 from random starts, and nothing below 131700 when started from the τ₃⊗τ₃ product at
  temperatures 0.6 to 3; Q⁻(13,2) quick run 2421861 (family 2351644). So for Q⁻ (and W) the product assignments
  remain the best known on 5 to 7 qubits, while for Q⁺ direct search beats them by 8% (6 qubits) and 4% (7 qubits).
- Gap anatomy for Q⁻(9,2) (notes/plan_gaps.md): of the 586 lines between 6501 and 7087, about 253 come from
  the 4-qubit signed operator (the relaxed Φ bound 3318 vs best found 3064.7) and about 334 from the {±1±i}
  discreteness of the completion C. Proving Φ ≤ 3064.7 would give Q⁻(9,2) ≥ 6753 and W(9,2) ≥ about 29906;
  neither step is within reach of a finite check (Φ is a max over 2^255 sign patterns).

## R22. **The symplectic-section bound for every number of qubits** — Lean, kernel-only (`SectionQSecGen.lean`)
Statement (`QPs_sec_gen M`, n = M + 3 qubits, every M ≥ 0):
  (32·4^M − 4·2^M) · deg W(M+2) ≤ (8·4^M − 4·2^M) · deg Q⁺(M+3),
i.e. deg Q⁺(2n−1,2) ≥ (2ⁿ−1)/(2ⁿ⁻²−1) · deg W(2n−3,2) for every n ≥ 3. Axioms: propext, Classical.choice,
Quot.sound only (no native_decide). Before this run R17 was in Lean only for n = 4, 5, 6 (native point counts).
Proof: the three counts that `QPs_sec_bound` needs are computed for all n by character sums over F₂^{2n}:
`gauss0` Σ(−1)^{q⁺(x)} = 2ⁿ (induction), `gaussG` Σ(−1)^{q⁺(x)+ω(u,x)} = (−1)^{q⁺(u)}2ⁿ (shift x ↦ x+u),
`orth0` Σ(−1)^{ω(u,x)} = 0 for u ≠ 0; then `two_card_ns` (2T = 4ⁿ − 2ⁿ), `four_card_ptcov` (a singular point is
orthogonal to (4ⁿ − 2·2ⁿ)/4 nonsingular points, hence c = (4ⁿ − 4·2ⁿ)/8 sections per line via `cov_of_pt`), and
`eight_card_trans` (8·#{y : q⁺y = 1, ω(y₀,y) = ω(y,x) = 1} = 4ⁿ − 4·2ⁿ > 0), which gives transitivity (`trans_gen`).
Instances re-derived from the general theorem: `QPs6_sec'` (2016·W9 ≤ 480·Q⁺11), `QPs7_sec` (8128·W11 ≤ 1984·Q⁺13).

Exactness question (Lean, kernel-only): equality forces divisibility — `QPs6_exact_dvd`: 5 ∣ deg W(9,2);
`QPs7_exact_dvd`: 31 ∣ deg W(11,2). The best known values 31479 and 553140 are not multiples, so if they are the true
values the bound is not attained at n = 6, 7. Conditional lower bounds: `QPs6_ge_of_W9` (deg W(9,2) ≥ 31479 ⇒
deg Q⁺(11,2) ≥ 132212; upper 132391) and `QPs7_ge_of_W11` (deg W(11,2) ≥ 553140 ⇒ deg Q⁺(13,2) ≥ 2266090).
Equality at n is equivalent to an optimal Q⁺ assignment that is W-optimal on every nonsingular section (averaging
argument); this holds at n = 4 and, by R19, at n = 5 (if W(7,2) = 1575). So "exact for all n" is open but would
require new W values divisible by 2^{n−2} − 1; the corrected guess deg Q⁺ = ⌈(2ⁿ−1)/(2ⁿ⁻²−1)·deg W⌉ is consistent
with every known value.

## R23. Q⁺(13,2) witness checked by the repository checker — computed only
The 2336823 witness (`work/witnesses/witness_Qp13_2.txt`, 8255 values in certify.py point order) gives exactly
2336823 violated lines under `certificates/certify.py` (geometry 8255 points, 5720715 lines). Not in Lean.

## R24. **deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975 in one Lean build** — Lean (`YeBridge.lean`); one native sign table
Theorems: `W7_ge_1575`, `W7_eq_1575` (deg W(7,2) = 1575), `QPs5_eq_6975` (deg Q⁺(9,2) = 6975).
- The lower bound deg W(7,2) ≥ 1575 is Zhaoting Ye's kernel-only proof (`FourQubitMagic.frustPairs_W72_ge_1575`,
  github.com/LingyeNBird/four-qubit-contextuality-magic, MIT; via deg Q⁻(7,2) ≥ 315 on all 120 elliptic quadrics
  by an orbit-DPLL certificate, then double counting). Credit is Ye's (and Jonah / Li–Gupta–Ganesh for the values).
- We backported Ye's library from Lean/Mathlib v4.36.0 to our v4.31.0 (folder `FourQubitMagic/`, built as a second
  library). Edits are proof-preserving only: one import path, `public import Mathlib.Tactic`, `rfl` on Boolean
  certificates → `decide +kernel` (still kernel-only), higher recursion limits, two `positivity` calls written out,
  and in `FourQubitW52DPLLSoundness.lean` two bridging lemmas (`Nat.beq x y = (x == y)`, `Nat.ble x y = decide (x ≤ y)`,
  true in both versions but definitional only in 4.36). 31 of Ye's 32 modules build; `TwoQubitExactMin` (Ye's
  two-qubit side result, not used here) still has one unsolved goal.
- Bridge: Ye's labels are definitionally ours; `symp = omega` for every n (`symp_eq_omega`). Ye's product signs and
  ours differ by a coboundary on commuting pairs: gammaBit(p,q) = sgnF(p,q) + h(p) + h(q) + h(p+q) with
  h(p) = C(#Y(p), 2) mod 2 (`gamma_cob4`, native_decide over 4 qubits; found by solving the F₂ system: the solution
  space is h + linear forms + ⟨q⁺⟩). So s ↦ (−1)^{s(p) + h(p)} matches violated lines with Ye's frustrated pairs
  (`frustPairs_yeSign`), giving deg W(7,2) ≥ 1575; the upper bound is the repository witness (`W7_le_1575`).
- deg Q⁺(9,2) ≥ 6975 then follows from the kernel-only general section bound R22 at n = 5 (496·1575/112 = 6975),
  and ≤ 6975 is the repository witness (`Qp9_le_6975`). Axioms of `QPs5_eq_6975`: propext, Classical.choice,
  Quot.sound, plus native certificates `gamma_cob4` and `Qp9_witness` only.
So the paper's open value Q⁺(9,2) is now settled in Lean (Jonah's claimed 6975 confirmed).

## R25. **deg Q⁻(7,2) = 315** — Lean (`YeBridgeQm.lean`, `Qminus7_eq_315`, `QMs3_eq_315`)
Our Q⁻(7,2) point set `QM` (q⁺ + x₀ + z₀ = 0) is Ye's `Qminus c₀` for c₀ = Y⊗I⊗I⊗I (`qminus_eq_quadForm`, native over
256 points); the same twisted sign map turns Ye's `frustPairs_Qminus72_ge_315` into deg Q⁻(7,2) ≥ 315, and the
repository witness gives ≤ 315. This closes the paper's gap 291 ≤ deg Q⁻(7,2) ≤ 315 (and the 216 in the paper).
Native certificates: the sign twist and point identification here, plus the repository's existing Q⁻(7,2) bridge
certificates for the upper bound. Lower bound credit: Ye (and Jonah / Li–Gupta–Ganesh for the value).
Checked and discarded: the Q⁻ analogue of R22 (nonsingular sections of Q⁻ are also symplectic) gives
deg Q⁻(2n−1,2) ≥ (2ⁿ+1)/(2ⁿ⁻²+1)·deg W(2n−3,2): 215 at n = 4 and 5775 at n = 5, below 291 and 6501 (computed only).

## Computed only (not in Lean)
- The odd-elliptic products noted here before are now formalized (R15, R16).
- Annealing over 5-qubit blocks found e₅ with V_W = 31479 and V_Q⁻ = 7087 at once (τ₅ = 147052, σ = 34252); e₅ ⊕ h₃
  gives Q⁻ on 8 qubits ≤ 40204188, now superseded by R16's 40172820. Not formalized.

## Upper-bound searches (simulated annealing, /tmp/sa, 15 CPU-min per run)
- Q⁻(7,2): reaches 315 in seconds (matches the claimed exact value).
- Q⁻(9,2): 7087 from the repo witness and twice from random starts; nothing lower. Gap now 6501 ≤ deg ≤ 7087.
- Q⁺(9,2): 7740 from random start, worse than the known 6975. No new upper bounds.
- Tabu search (/tmp/sa/tabu.c): Q⁻(9,2) stuck at 7087, Q⁺(9,2) at 6975, W(9,2) at 31479.
- W(11,2): annealing and tabu started from the paper's 553140 assignment: nothing below 553140. Random starts: 568135.
- Q⁻(11,2): annealing and tabu from the 131700 product: nothing lower. Random starts: 134663. Other product splits:
  139079, 138240, 139068.

## Negative / checked
- Q⁺(11,2): an earlier note gave "Q⁺(11,2) ≥ 120923" conditional on the section–square law; that route fails (next
  item). The same number is now proved in Lean by a different argument (R17, symplectic sections).
- Hyperbolic quadrics: the same section argument gives a symmetric (not antisymmetric) C, so only μ_max enters;
  the asymptotic constant is √2, no gain over the spectral bound (a naive version would contradict 315 for Q⁺(7,2)).
- Adding "Σμ³ ≤ 6d(L_W − 2·deg W(2N−1))" (section lines are lines of Q⁻) does not bind at the optimum (N = 3:
  6930 vs cap 9072).

## Still open
- Q⁻(9,2): 6501 ≤ deg ≤ 7087. (Q⁻(7,2) = 315, W(7,2) = 1575, Q⁺(9,2) = 6975 are now in Lean: R24, R25.)
- Q⁻ on 6 to 11 qubits: closing the 2 to 5% gaps of R13 (better blocks, or a sharper lower bound).
- Whether product assignments are optimal for quadrics asymptotically (the upper ratio tends to 1/2 like the lower).
- Q⁺(11,2): 120923 ≤ deg ≤ 132391 in Lean (R18). Q⁺(13,2): 2161545 ≤ deg ≤ 2336823 (R20, computed).
- Q⁺ on 7 to 11 qubits: lower bounds from R22 (Lean, every n), upper bounds from R14/R16/R20. Is R22 an equality
  for every n? Needs 5 | deg W(9,2) at n = 6 and 31 | deg W(11,2) at n = 7 (R22).
- Rate constants: W and Q⁻ in [0.508, 1]; Q⁺ in [0.508, √2].

# Seven-results run (started 2026-12-19; plan: notes/plan_seven.md)

## R26. **Degree ⇔ maximal magic; exact maximal Pauli ℓ1 norm on 4 qubits** — Lean (`MagicLink.lean`, `MagicExact.lean`)
Setting: X induced on N qubits, d = 2^N, F = d|X|, Σ_X(v) = Σ_{a∈X}|⟨v|P_a|v⟩| (restricted stabiliser norm; for X = all
non-identity Paulis, Σ_X + 1 is the stabiliser norm, i.e. 2·log₂((Σ_X+1)/d) is the stabiliser Rényi entropy M_{1/2}).
- `sharp_cube_lower` (kernel): Hermitian M, v with ⟨v|M|v⟩ ≥ s‖v‖² ⇒ a top eigenvalue E ≥ s with
  tr M³ ≥ E³ + (2ν+μ)(tr M² − E²) − (ν²+2νμ)(tr M − E) + (D−1)ν²μ whenever all x with
  (tr M − E − x)² ≤ (D−2)(tr M² − E² − x²) satisfy x ≥ μ. Proof: Cauchy–Schwarz puts every other eigenvalue ≥ μ, then
  Σ(x−ν)²(x−μ) ≥ 0. Sharpens `cube_trace_lower`; tight exactly for spectra {E, μ, ν^{D−2}}.
- `deg_of_magic` (magic ⇒ degree): Σ_X(v) ≤ c‖v‖² for all v ⇒ deg X ≥ |L|/2 − B(c)/(12d).
- `magic_of_deg` (degree ⇒ magic): deg X ≥ D₀ ⇒ for every state the sharpened cubic inequality with right side
  d(6|L| − 12D₀) holds at some E ≥ Σ_X(v)/‖v‖². So degree lower bounds and upper bounds on maximal restricted magic
  are the same statements, two-sided.
- `stabnorm_W4_le`: every 4-qubit state has Σ_{P≠I}|⟨P⟩| ≤ 21 + 16√6 ≈ 60.19 (stabiliser norm ≤ 22 + 16√6 ≈ 61.19,
  M_{1/2} ≤ 2 log₂((22+16√6)/16) ≈ 3.871 against the trivial 4). Uses deg W(7,2) ≥ 1575 (Ye's kernel proof via R24,
  one native sign table).
- `stabnorm_QP9_le`: every 5-qubit state has Σ_{a∈Q⁺(9,2)}|⟨P_a⟩| ≤ 45 + 56√2 ≈ 124.20 (uses deg Q⁺(9,2) = 6975, R24).
- Attainment (computer-assisted, exact integer arithmetic, work/seven/minpoly_check.py): the repository witness
  operators satisfy M³ − 39M² − 1221M − 3285 = 0 (W(7,2), spectrum {21 ± 16√6, (−3)^14}) and
  M³ − 87M² − 4517M − 12741 = 0 (Q⁺(9,2), spectrum {45 ± 56√2, (−3)^30}); their top eigenvectors attain both bounds.
  So these maxima are exact. Lean attainment not done yet.
- Converse bounds that are not tight (computed): Q⁻(7,2): Λ* ≤ 37.52 (best state 28.18; the witness spectrum has a
  doubly degenerate top eigenvalue); Q⁻(9,2): ≤ 112.86; W(9,2): ≤ 178.30 (trivial).
Literature: Liu et al. arXiv 2502.17550 (maximal M₂ for two qubits, α = 2); Ye, two-qubit Lean work; no 4-qubit
value of the α = 1/2 maximum found (search 2026-12-19). New.

## R27. **Log-qubit hardness: the XOR-level core** — Lean, kernel-only (`GadgetLog.lean`)
Each equation of an E3 system is replaced by a Peres–Mermin gadget on the 4 copies of each of its 3 variables
(12 target slots, 21 auxiliary slots, 18 equations: 12 split equations, 3 rows, 3 columns; right side β on the third
column). Each auxiliary slot lies in exactly two gadget equations (`gvar_count`, decide), so the gadget equations sum to
the lifted target (`gad_sum`). `gad_local`: every auxiliary assignment costs ≥ [target violated], and the explicit
assignment `gwit` costs exactly that. `gad_opt`: OPT(gadget system) = OPT(original), exactly.
Computer tests of the Pauli realisation (work/seven/hard_gadget.py): Z-parts from O(log n) random homogeneous solutions,
two extra qubits for the PM operators; instances with 6–8 variables, 10–14 equations, 26 qubits: induced lines = gadget
lines, CP-SAT degree = OPT in every run. Realisation theorem in Lean: next.

## R28. **k-qubit barrier** — Lean (`Barrier.lean`)
`sub_deg_le_rho`: every sub-configuration S ⊆ W(2M−1,2) has deg S ≤ ρ_M|L(S)|. `k_qubit_barrier`: any fractional
packing (weighted average) of witnesses each isomorphic to a configuration on ≤ k qubits has value ≤ ρ_k·|L(C)|
(kernel modulo the inputs). `rho4_eq`: ρ₄ = 5/17; `kappa4_eq`: (1/2 − ρ₄)·2² = 14/17 (both via deg W(7,2) = 1575).
Barrier values (4-qubit averaging, ρ₄ = 5/17): Q⁺(9,2) 6975 (= the true degree; R22 is such an average),
Q⁻(9,2) 5775 (= LGG v2's bound; our 6501 is above it, the section–square argument is not an average),
W(9,2) 25575 (spectral 28791 is above it). W(2N−1,2): ρ_{N−1} < ρ_N for 3 ≤ N ≤ 11 (`rho_strict_chain`), so no exact
value of W beyond 3 qubits can come from averaging over smaller pieces.

## R29. **Two-sided rate for W, Q⁺, Q⁻** — Lean (`Rates.lean`)
`ratio_le_rho` + `deficit_lower_sub`: every X ⊆ W(2N−1,2) has 1/2 − deg/|L| ≥ 0.255·2^{−N/2} (N ≥ 7): the quadric
lower rate (paper's open problem 7) follows from transfer alone. `lines_QPs` (kernel): 48|L(Q⁺(2n−1,2))| =
(4ⁿ + 2ⁿ − 2)(4ⁿ + 2·2ⁿ − 8). `QPs_ratio_ge`: ρ(Q⁺ on n qubits) ≥ ρ_{n−1} (R22 + line counts).
`rate_three` (n ≥ 8): 0.255·2^{−n/2} ≤ 1/2 − ρ ≤ c·2^{−n/2} with c = 1 (W, Q⁻) and c = √2 (Q⁺).

## R30. **Noise thresholds** — Lean algebra (`Noise.lean`); win formula from Bodor et al. (paper-level)
With n Werner pairs of fidelity F, S_Q = 1/2 + ((4F)ⁿ − 1)/(2(4ⁿ − 1)) (Bodor–Homa–Naszvadi–Koniorczyk, arXiv
2612.12092, Prop. 2). `certifies_iff`: S_Q > 1 − ρ/3 ⇔ (4F)ⁿ > 1 + (4ⁿ − 1)(1 − 2ρ/3). `certifies_W`: two-sided
sufficient/necessary conditions for every n ≥ 7 from the rate. `threshold_W4`: W(7,2) certifies iff (4F)⁴ > 206,
F̃₄ = 206^{1/4}/4 ≈ 0.9471 (exact; Bodor et al. have exact values only up to 3 qubits for W: 0.954, which we reproduce).
Brackets (computed from the Lean conditions): F̃ ∈ [0.9467, 0.9552] (n = 7), [0.9525, 0.9578] (8), [0.9571, 0.9606] (9),
[0.9610, 0.9632] (10); asymptotically 1 − F̃ = ln(3/2)/n − Θ(2^{−n/2}/n). `parity_noise`: the parity test with
measurement visibility η certifies iff η³ > 1 − 2ρ, i.e. η = Θ(2^{−n/6}) suffices for W.

## R31. **Log-qubit hardness: abstract configuration and realisation theorem** — Lean, kernel-only (`GadgetReal.lean`)
`PsiG S`: the configuration whose lines are the gadget equations (signs = gadget right-hand sides); `gset_inj`: distinct
gadget equations have distinct variable sets; `deg_PsiG`: deg Ψ(S) = OPT(S). `deg_realize`: for any injective map e of the
gadget variables into N-qubit labels such that the induced configuration of the image has exactly the lines e(Ψ) with the
same signs, deg = OPT(S). What remains outside Lean for the full hardness statement: that the random-Z-part construction
with O(log n) qubits satisfies the hypotheses of `deg_realize` (paper proof + computer tests), and the complexity
corollaries (as for the paper's existing hardness section).

Build + audit (2026-12-20 10:46 UTC): `lake build` 8679 jobs OK; AuditSeven: 49 theorems OK (kernel-only except
stabnorm_W4_le (1 native certificate: the Ye sign table), stabnorm_QP9_le (4), rho4_eq/kappa4_eq (2), threshold_W4).
Audit list: notes/audit_seven.txt. Zip: zips/pauli_lean_R31_seven_2026-12-20.zip.

## R32. **Item 7: the constant κ_N = (1/2 − ρ_N)·2^{N/2}** — Lean (`Constant.lean`) + analysis
Proved: `kappa_le_of_magic` / `kappa_ge_of_state` (κ_N bounded above and below by the normalised maximal restricted
stabiliser norm, both directions, kernel-only); exact values `kappa2_eq` κ₂ = 3/5, `kappa3_eq` κ₃ = (3/5)√2 ≈ 0.849,
`kappa4_eq'` κ₄ = 14/17 ≈ 0.824; `kappa_not_mono`: κ₂ < κ₃ and κ₄ < κ₃, so κ_N is **not monotone**;
`kappa5_bracket`: 0.78 ≤ κ₅ ≤ 0.956. From the best known bounds (computed, not new theorems): κ₆ ∈ [0.831, 0.977],
κ₁₁ ∈ [0.667, 0.999]. All N: liminf κ_N ≥ 0.255 (Lean, R29), ≥ 0.289 (ours v1.0, Lean), ≥ (2/π)^{3/2} ≈ 0.508
(measure-and-assign, paper proof); limsup κ_N ≤ 1 (Lean, R7/R29).
Status: **open.** Whether κ_N converges is not settled. What we can say: (i) every exactly known value (N = 2, 3, 4) and
every bracket (N = 5, 6) lies well above 0.508, so 0.508 is a lower bound on the liminf, not a candidate for the limit;
(ii) the tensor-product rule only gives supermultiplicativity of 2^{−N/2}κ_N up to constants, which by Fekete says
nothing about κ_N itself; (iii) the non-monotonicity rules out a monotone-limit proof. A proof of convergence would need
an asymptotic formula for the maximal restricted stabiliser norm of N-qubit states (the magic side, R26), which is not
known either. Honest summary for the paper: 0.508 ≤ liminf κ_N ≤ limsup κ_N ≤ 1, small values exact, not monotone.

## R33. **Item 5 completed: maximal magic is attained** — Lean (`MagicAttainCore.lean`, `MagicAttain.lean`, `MagicAttain9.lean`)
New exact arithmetic for Pauli sums: a table A : V N → ℤ[i] stands for Σ_c A(c)P_c, and `toMat_cmul` proves that `cmul`
multiplies such sums exactly (kernel-only), so a matrix polynomial identity reduces to 4^N integer checks.
`eigvec_of_cubic` (kernel): if M³ = αM² + βM + γ with roots −3, l, l' and tr((M + 3)(M − l')) ≠ 0, a column of
(M + 3)(M − l') is an eigenvector for l. `attain_of_cubic` (kernel): for M = Mg X g with l' ≤ 0, some state has
Σ_{a∈X}|⟨P_a⟩| ≥ l‖v‖². Instances: the sign matrix of the optimal W(7,2) witness satisfies (M + 3)(M² − 42M − 1095) = 0
(`Mg_W7wit_cubic`), and that of the optimal Q⁺(9,2) witness satisfies (M + 3)(M² − 90M − 4247) = 0 (`Mg_Qp9wit_cubic`);
both checked with native_decide on the coefficient tables (the tables were generated independently in Python by
work/seven/gen/gen_H.py and reproduce Lean's own evaluation). Results:
`stabnorm_W4_attained`: max over 4-qubit states of Σ_{P≠I}|⟨P⟩| = **21 + 16√6** exactly (stabiliser norm 22 + 16√6);
`stabnorm_QP9_attained`: max over 5-qubit states of Σ_{a∈Q⁺(9,2)}|⟨P_a⟩| = **45 + 56√2** exactly.
Both directions are now Lean theorems (upper: R26; attained: here).

Build + audit (2026-12-20 11:41 UTC): `lake build` 8683 jobs OK; AuditSeven: 74 theorems OK, 0 FAIL. New native
certificates: the two cubic identities (Mg_W7wit_cubic 2, Mg_Qp9wit_cubic 3, counting table checks) and the inherited
ones (rho2_eq, kappa2_eq: 8; kappa_not_mono: 9). Landscape table: notes/landscape_table.md and .tex.
Zip: zips/pauli_lean_R33_seven_2026-12-20.zip.

## R34. **Item 6 completed: the log-qubit reduction in Lean** (`GadgetSepCheck`, `GadgetSep`, `GadgetStruct`, `GadgetCount`, `GadgetEmbed`)
`log_qubit_reduction`: for every E3 system S (ν variables, ε equations) and every m with (4|ν| + 21|ε| + 1)³ < 2^m there
is an induced Pauli configuration X on m + 2 qubits, |X| = 4|ν| + 21|ε|, with **deg(X) = OPT(S)** (no additive constant).
So m + 2 = 3 log₂(4|ν| + 21|ε|) + O(1) qubits suffice. Proof, all in Lean:
- one gadget (`gad_aux_two`, `gad_weight_three`): every set of its 18 lines, all 2^18, checked with bit arithmetic
  (`chk1_all`, `chk2_all`, the two native certificates), with proved bridge lemmas to the Finset statements;
- structure lemma (`wT_structure`, kernel given the two checks): in the F₂-span of the gadget line vectors of any E3
  system, the nonzero vectors of weight ≤ 3 are exactly the line vectors;
- counting (`count_sep`, kernel): m vectors of the homogeneous-solution space separate any W with |W| < 2^m; applied
  with the double-annihilator lemma from Mathlib (`exists_zeta`): Z-parts ζ that sum to zero on every gadget line and
  on no other set of 1–3 points;
- labels (`lines_XG`, `sign_XG`): x = (0 | τ), z = (ζ | τ), τ a Peres–Mermin square on 2 extra qubits for equations with
  right-hand side 1 (`tauLoc_sum/comm/sgn`, decide); the induced configuration has exactly the gadget lines with the gadget
  signs, and `deg_realize` (R31) gives deg = OPT.
Complexity corollaries (inapproximability within every constant, quasi-NP-hardness within 2^{log^{1−ε} n}, W[1]-hardness,
polynomial density) follow from the known hardness of Min-3-Lin(2) / Nearest Codeword / MLD exactly as in the paper's
hardness section; they are paper-level, not Lean.

## R35. **Werner-pair value of the W(2n−1,2) game, derived in Lean** (`Werner.lean`)
n Werner pairs written in the Bell basis (mixture of (P_c ⊗ 1)|Φ⟩, weight Π_i (F or (1−F)/3)); Alice measures her
line's commuting Paulis, Bob the transpose of his point; uniform ordered line and point. `twisted_win`: under
(P_c ⊗ 1)|Φ⟩ a question is won iff ω(x, c) = 0. `werner_corr`: Σ_c w(c)[ω(x,c)=0] = (1 + η^{wt x})/2, η = (4F−1)/3.
`sum_eta_wt`: Σ_x η^{wt x} = (1+3η)^n. **`werner_value`** (n ≥ 2): winning probability = SQ n F = 1/2 + ((4F)ⁿ − 1)/(2(4ⁿ − 1)),
kernel-only. So R30's thresholds no longer rest on Bodor et al.'s formula. Not formalised: that the Bell-basis mixture
equals the n-fold tensor power of single-pair Werner states (a standard identity; it is how the state is defined here).

## R36. **κ₅, κ₆ gaps: searched, not narrowed** (computations, work/seven/ksearch/)
Tabu search (C, 4 runs × 4 min, ~65M flips each, random and witness starts) on W(9,2): every run stops at exactly 31479
violations, the known upper bound. This is evidence (not proof) that deg W(9,2) = 31479, i.e. κ₅ ≈ 0.7806, the lower end
of the bracket; the open side is the lower bound 28791 on the degree, which needs a new proof idea (averaging is capped
by the barrier, R28). W(11,2): 4 runs × 7 min reach 568039–568607, worse than the known product witness 553140, so no
improvement. Brackets unchanged: κ₅ ∈ [0.78, 0.956] (Lean), κ₆ ∈ [0.831, 0.977] (computed from the best known bounds).

Final build + audit (2026-12-20 13:35 UTC, end of the seven-results run): `lake build` 8689 jobs OK;
AuditSeven: 126 theorems OK, 0 FAIL (list in notes/audit_seven.txt). Item 6 rests on 2 native certificates (the
exhaustive gadget checks); R35 is kernel-only. Zip: zips/pauli_lean_R36_final_2026-12-20.zip. Run stopped here at the
user's request (17:14 IST): no further items.
