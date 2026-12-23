# Landscape of contextuality degrees of multi-qubit Pauli configurations (as of 2026-12-20)

Status key — **K**: Lean theorem, kernel-only (propext, Classical.choice, Quot.sound); **K+n**: Lean theorem that also
trusts n native_decide certificates; **CA**: computer-assisted, not formally verified (SAT, annealing witness checked by an
independent checker); **C**: claimed in a preprint, not checked by us. "ours" = Zenodo 10.5281/zenodo.24567331 (v1.0,
2026-11-26) and this project's later runs (R-numbers in notes/results_log.md). ρ = deg/|L|.

Sources: [dB22] de Boutray, Holweck, Giorgetti, Masson, Saniga 2022 (SAT); [M24] Muller et al. 2024 (SAT, 2–3 qubits);
[M24h] Muller et al. (heuristic upper bounds, 4–6 qubits); [LGG1/2] Li, Gupta, Ganesh, arXiv 2610.26465 v1 (2026-10-20) /
v2 (2026-12-11); [J] B. W. Jonah, Aqora preprints 2026-10-20 (Zenodo 10.5281/zenodo.23510634); [Ye] Z. Ye, Lean library
github.com/LingyeNBird/four-qubit-contextuality-magic (Zenodo 10.5281/zenodo.25185609, 2026-12-14), backported in our
build (R24, R25); [D] A. S. Donahue, github 0thernes/hoggar-bound-lab (v1.4.0, 2026-11-10); [B] Bodor, Homa, Naszvadi,
Koniorczyk, arXiv 2612.12092 (noise thresholds).

## Exact values

| configuration | qubits | |L| | degree | first obtained | method | verification |
|---|---|---|---|---|---|---|
| W(3,2) doily | 2 | 15 | 3 | [dB22] | SAT / odd cycles | K (ours) |
| Q⁺(3,2) (Peres–Mermin grid) | 2 | 6 | 1 | classical | parity | K (ours) |
| Q⁺(5,2) | 3 | 105 | 21 | [M24] | SAT | K+ (ours, sections) |
| Q⁻(5,2) | 3 | 45 | 9 | [M24] | SAT | K (R4, section–square) + witness |
| W(5,2) | 3 | 315 | 63 | [M24] | SAT | K+ (ours: spectral bound is tight; witness native) |
| Q⁺(7,2) | 4 | 1575 | 315 | [LGG1] | SAT-certified classification | K+ (ours: spectral 2-line proof; R17 sections) |
| Q⁻(7,2) | 4 | 1071 | 315 | [J] (claimed 10-20), [LGG2] | computer-assisted; [Ye] orbit-DPLL in Lean | K (Ye) ; K+ in our build (R25 sign bridge) |
| W(7,2) | 4 | 5355 | 1575 | [J], [LGG2] | via Q⁻(7,2) and double counting | K (Ye); K+1 in our build (R24) |
| Q⁺(9,2) | 5 | 23715 | 6975 | [J], [LGG2] | our R22 sections + W(7,2) = 1575 | K+ (R24: kernel section bound, native witness and sign table) |
| X₄₉₆ (5-qubit, flat state) | 5 | 10880 | 480 | ours (v1.0) | spectral bound tight (flat state) | K+ (ours); [D] claims a degree-480 configuration, possibly the same |

## Open values (best bounds)

| configuration | qubits | |L| | lower (who, method, status) | upper (who, method, status) | gap |
|---|---|---|---|---|---|---|
| Q⁻(9,2) | 5 | 19635 | 6501 (R4, section–square relaxation, K) — prev. 5775 [LGG2], 4873 (ours v1.0) | 7087 ([M24h]; witness, K+) | 586 |
| W(9,2) | 5 | 86955 | 28791 (R5, transfer from Q⁻, K) — prev. 28786 (ours v1.0 spectral) | 31479 ([M24h]; witness, K+) | 2688 |
| Q⁺(11,2) | 6 | 365211 | 120923 (R17/R22, sections, K) | 132391 (R18, annealing witness, K+1) | 11468 |
| Q⁻(11,2) | 6 | 332475 | 125624 (R4, K) — prev. 97787 [LGG2] | 131700 (R10/R16, product witness, K+) | 6076 |
| W(11,2) | 6 | 1396395 | 527621 (ours spectral; R5, K) | 553140 (ours, τ₃⊗τ₃ product = [M24h], K+) | 25519 |
| Q⁺(13,2) | 7 | 5720715 | 2161545 (R22 with W(11,2) lower, K) | 2336823 (R20, witness, CA) / 2432556 (R16, K+) | — |
| Q⁻(13,2) | 7 | — | 2252409 (R4, K) | 2351644 (R16, K+) | — |
| W(13,2) | 7 | 22362795 | 9227612 (R5, K) | 9641268 (ours products, K+) | — |
| W(15..19,2) | 8–10 | see tab:rho | R5 (K) | ours products (K+) | 3–5% |
| W(21,2) | 11 | 1466013756075 | 700635949014 (R5, K) | 711394948848 (R11, K+) | 1.5% |
| Q^±(2n−1,2), n = 8..14 | | | R4 / R22 (K) | R16 closed-form families (K+) | ≤ 5% |

## All N (asymptotics)

| family | statement | status |
|---|---|---|
| W(2N−1,2) | 0.255·2^{−N/2} ≤ 1/2 − ρ_N ≤ 2^{−N/2} (N ≥ 7); liminf (1/2 − ρ_N)2^{N/2} ≥ 0.289 | K (ours) |
| W(2N−1,2) | liminf (1/2 − ρ_N)2^{N/2} ≥ (2/π)^{3/2} ≈ 0.508 (measure and assign) | paper proof (ours) |
| Q⁻(2N−1,2) | 0.255·2^{−N/2} ≤ 1/2 − ρ ≤ 2^{−N/2} | K (R7 upper, R29 lower) |
| Q⁺(2N−1,2) | 0.255·2^{−N/2} ≤ 1/2 − ρ ≤ √2·2^{−N/2} | K (R29) |
| any N-qubit configuration | ρ ≤ ρ_N (extremality); k-qubit averaging ≤ ρ_k (barrier) | K (ours, R28) |
| κ_N = (1/2 − ρ_N)2^{N/2} | κ₂ = 0.6, κ₃ = 0.849, κ₄ = 14/17 ≈ 0.824, κ₅ ∈ [0.78, 0.956] (search suggests κ₅ ≈ 0.7806, R36); not monotone | K / K+ (R32) |
| κ_N vs magic | φ(λ_N) ≲ κ_N ≲ λ_N, λ_N = normalised maximal stabiliser norm | K (R26, R32) |

## Maximal magic obtained from degrees (R26)

| quantity | value | status |
|---|---|---|
| max over 3-qubit states of Σ_{P≠I}|⟨P⟩| | 21 (Hoggar fiducials) | ours v1.0 |
| max over 4-qubit states of Σ_{P≠I}|⟨P⟩| | 21 + 16√6 ≈ 60.19 (stabiliser norm 22 + 16√6) | upper K+1, attained K+3 (R33): both directions Lean |
| max over 5-qubit states of Σ_{a∈Q⁺(9,2)}|⟨P_a⟩| | 45 + 56√2 ≈ 124.20 | upper K+4, attained K+7 (R33): both directions Lean |
| max over 4-qubit states of Σ_{a∈Q⁺(7,2)}|⟨P_a⟩| | 45 (flat) | ours v1.0 |

## Complexity

| problem | result | status |
|---|---|---|
| Deg, IndDeg | NP-complete (also real observables) | paper (ours v1.0) |
| induced degree, approximation | exact reduction deg = OPT from E3-Lin(2) on 3 log₂ n + O(1) qubits; hence NP-hard within any constant, quasi-NP-hard within 2^{log^{1−ε} n}, W[1]-hard, density ≥ n^{−O(1)} | reduction K+2 (R34, `log_qubit_reduction`); corollaries paper. Before: 2 − δ (ours v1.0) |
| dense regime D(X) → ∞ | approximable within 1 + o(1) | K (ours v1.0) |

## Noise (R30)

| setting | threshold | status |
|---|---|---|
| W(5,2) game, Werner pairs | F > 0.9542 | [B]; reproduced (K, R30 + R35) |
| W(7,2) game, Werner pairs | F > 206^{1/4}/4 ≈ 0.9471 | K+2 (exact degree) |
| W(2n−1,2) game, n ≥ 7 | two-sided bracket, 1 − F̃ = ln(3/2)/n − Θ(2^{−n/2}/n) | K: algebra (R30) and win formula from the measurements (R35) |
| parity test, measurement visibility η | η³ > 1 − 2ρ, i.e. η = Θ(2^{−n/6}) | K (algebra) |
