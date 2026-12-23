# Plan for the seven new results (run started 2026-12-19 04:03 UTC)

User's request (19 Dec): seven items for "Almost half wrong", in Lean, rigorously, hardest first, keep going.
Rules for this run: everything claimed as proved is a Lean theorem (no sorry, axiom audit; native_decide
labelled). Paper-only and numerical results are labelled. Log continues as R26+ in results_log.md.
Work tree: /tmp/work/lean (copy of pauli/work/lean, Lean 4.31 + Mathlib v4.31.0), synced back after each result.
Scripts for this run: pauli/work/seven/.

Notation. X ⊆ F₂^{2N}∖0 induced, n = |X|, d = 2^N, F = d·n, L = |L_X|. Excess E(X) = L/2 − deg X, so
12·d·E(X) = max_g tr M_g³ (trace identity). Λ*(X) = max over unit v of Σ_{a∈X} |⟨v|P_a|v⟩|
(= max_g λ_max(M_g)); λ(X) = Λ*(X)/√F ∈ (0,1]. κ_N = (1/2 − ρ_N)·2^{N/2}.

## The seven items: precise statements and what exists

1. **Barrier.** If every member of a family S of sub-configurations of C is k-qubit realisable (embeds into
   W(2k−1,2)), then every fractional packing / weighted average of their degrees is ≤ ρ_k·|L(C)|. Hence any lower
   bound beyond ρ_k|L(C)| needs non-averaging input (integrality, spectral) or a computation on > k qubits.
   Exists: `packing_le_ratio`, `rho_max`, `rho_mono`, `three_qubit_barrier` (k = 3). Missing: general k, the
   realisability criterion (u + r ≤ 2k) wired in, and the table of barrier values. Exact ρ₄ = 1575/5355 = 5/17 is
   now known (R24), so the 4-qubit barrier values are exact: Q⁺(9,2): 5/17·23715 = 6975 (= the true degree: the
   averaging bound R22 is exactly this); Q⁻(9,2): 5775 (our 6501 beats it, by section–square, not an average);
   W(9,2): 25575 (spectral 28791 beats it).
   Difficulty: easy.

2. **Two-sided rate for W, Q⁺, Q⁻.** For each family, c₁·2^{−N/2} ≤ 1/2 − ρ ≤ c₂·2^{−N/2}.
   Exists: W both sides (W_lower: c₂ = 1; delta_lower/rate_explicit: c₁ = 0.255 for N ≥ 7, liminf ≥ 0.289);
   Q⁻ upper side c₂ = 1 (R7 QMs_ratio); Q⁺ lower bound on degree via sections (R22).
   Key observation: the quadric lower side is free: ρ(Q^±) ≤ ρ_N by extremality (`rho_max`), so
   1/2 − ρ(Q^±) ≥ 1/2 − ρ_N ≥ 0.255·2^{−N/2}. Open problem 7 of the paper is answered by transfer alone.
   Q⁺ upper side: R22 + line counts give ρ(Q⁺(n)) ≥ ρ_{n−1}, so 1/2 − ρ(Q⁺) ≤ √2·2^{−n/2}.
   Difficulty: easy (assembly + line-count lemmas).

3. **Landscape table.** Every configuration, best bounds, who, method, verification status. Built last from the
   log and the literature (Jonah, Li–Gupta–Ganesh, Ye, de Boutray et al., Muller et al., Muller–Saniga,
   Bodor et al., Donahue). Files: notes/landscape_table.md and .tex.
   Difficulty: bookkeeping.

4. **Noise thresholds.** Bodor–Homa–Naszvadi–Koniorczyk (arXiv 2612.12092) treat line–point games of W and
   quadrics with a Werner pair of fidelity F per qubit: S_Q = (4ⁿFⁿ + 4ⁿ − 2)/(2(4ⁿ − 1)); exact thresholds up to
   n = 4 (partly), and for general n only 1 − F̃ ≤ ln(3/2)/n from the classical bound 14/15 and negative lines.
   Ours: with ω_c = 1 − ρ/3 and ρ = 1/2 − Θ(2^{−n/2}) the threshold satisfies
   F̃ⁿ = (ω_c-dependent closed form), giving 1 − F̃ = ln(3/2)/n − Θ(2^{−n/2}/n) with explicit constants, two-sided,
   for W, Q⁺, Q⁻; exact F̃ for W(7,2) (1575), Q⁺(9,2) (6975), Q⁻(7,2) (315). Also the global-depolarising game
   threshold and the parity test with noisy measurements (threshold η = (1 − 2ρ)^{1/3} = Θ(2^{−N/6})).
   Lean: the threshold algebra from classicalValue_eq + the rate theorems; the Werner-state win probability
   formula as a Lean theorem if the EPR machinery allows it (else stated as a hypothesis and labelled).
   Difficulty: medium.

5. **Magic link.** Two-sided bracket, for every induced X:
     h_d(Λ*(X)) ≤ 12·d·E(X) ≤ B(Λ*(X)) = Λ*F − F²/(dΛ*),
   where h_d(λ) = λ³ + μ³ + (d−2)ν³ with (μ, ν) the extremal "one low eigenvalue, the rest equal" spectrum
   (sharpening of cube_trace_lower using tr M = 0). So a degree lower bound is the same thing as an upper bound
   on the maximal restricted Pauli ℓ1 norm (stabiliser norm, SRE at α = 1/2), and vice versa.
   Computer finding (19 Dec): the optimal witnesses of W(7,2) and Q⁺(9,2) have spectra {λ, μ, (−3)^{d−2}}, which is
   exactly the extremal case. Hence, with deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975 (both Lean, R24):
     max over 4-qubit pure states of Σ_{P≠I}|⟨P⟩| = 21 + 16√6   (stabiliser norm 22 + 16√6 ≈ 61.19),
     max over 5-qubit states of Σ_{a∈Q⁺(9,2)}|⟨P_a⟩| = 45 + 56√2.
   (3 qubits: 21, Hoggar, known; Q⁺(7,2): 45, flat.) Literature check: two-qubit maximal magic (Liu et al.,
   arXiv 2502.17550, α = 2) and Lean two-qubit work by Ye; no 4-qubit α = 1/2 value found so far.
   Difficulty: medium (the sharpened eigenvalue lemma and the witness eigenvector in Lean).

6. **Hardness of approximation.** Paper has: induced, NP-hard within 2 − δ (ratio-2 artefact, Remark
   rem:unavoidable); sub-configurations within any constant; open problem 5 asks for hardness at polynomial
   spectral density, a realisation on O(log n) qubits, and W[1]-hardness of the induced degree.
   New construction (tested by computer 19 Dec, scripts work/seven/hard_gadget.py): every original variable x_v
   becomes four Z-only points y_{v,1..4} (x_v = Σ copies); every equation becomes a Peres–Mermin gadget with
   12 split lines attaching the 12 target copies (21 aux points, 18 lines, each aux point on exactly two gadget
   lines, gadget lines sum to the target). Z-parts = O(log n) random vectors of the homogeneous solution space
   of the line system (injective, and no zero-sum triples other than the lines); 2 extra qubits carry the PM
   operators for equations with b = 1. Then the induced configuration has exactly the gadget lines and
   deg = OPT(H,b) exactly (no additive constant). Tests: k = 6, 8 variables, 10–14 equations, 26 qubits: no extra
   lines, CP-SAT degree = brute-force OPT in every run; with too few qubits accidental lines appear (as expected).
   Consequences (paper level): induced degree NP-hard within every constant factor, quasi-NP-hard within
   2^{log^{1−ε} n} (from Min-Lin/Nearest Codeword), W[1]-hard (exact reduction from MLD), on O(log n) qubits, so
   spectral density D(X) ≥ n^{−O(1)}: the hard regime reaches polynomial density, matching the dichotomy up to a
   polynomial instead of an exponential gap.
   Lean plan: (a) XOR-level gadget theorem OPT(gadget system) = OPT(H,b) (generalised chain lemma for this
   gadget); (b) realisation theorem: given a separating map with the stated properties, the induced configuration
   is exactly the gadget lines with the right signs, so deg = OPT; (c) existence of the map with O(log n) qubits by
   counting (union bound), if feasible. Complexity corollaries stay paper-level (as in the current paper).
   Difficulty: hard (long formalisation), but the mathematics is in hand.

7. **The constant.** Does κ_N converge; is it near 0.508?
   Known: 0.255 ≤ κ_N ≤ 1 (N ≥ 7, Lean); liminf ≥ 0.289 (Lean), ≥ 0.508 (Kendall, paper). κ₄ = 0.8235 exactly
   (1575, Lean). Best assignments give κ_N ≈ 0.71–0.83 for N ≤ 10 (products), which decay like 0.97^N
   asymptotically, while measure-and-assign gives 0.508 in the limit. So the data do NOT point to 0.508 for small N.
   With item 5: φ-bracket h(λ_N) ≲ κ_N ≲ λ_N (λ_N normalised maximal stabiliser norm on N qubits), so
   κ_N → 1 iff λ_N → 1 (asymptotically flat states), and any limit of λ_N pins κ in [h(λ∞), λ∞].
   Existence of lim κ_N is a genuinely open question (no sub/super-multiplicativity in the right direction).
   Plan: (a) Lean the bracket and the exact value κ₄; (b) Lean brackets for κ_N, N ≤ 11 from the tables;
   (c) attack: improve the asymptotic upper constant below 1 (needs a uniform gap in maximal magic) or the lower
   constant above 0.508 (needs a strategy better than measure-and-assign); try κ-conjecture (κ(k)√k ≥ (2/π)^{3/2})
   on paper using the exact dyadic values; (d) report honestly what is proved and why the rest is stuck.
   Difficulty: hardest; likely open in full.

## Difficulty ranking and order of work
7 (hardest, open in full) > 6 (hard, construction found) > 5 (medium, new exact magic values) > 4 (medium) >
2 (easy) > 1 (easy) > 3 (bookkeeping).
Order: 7 first, with item 5's bracket as its main tool (so the bracket is proved first, inside item 7); then the
rest of 5; then 6; then 4, 2, 1; table 3 last.
