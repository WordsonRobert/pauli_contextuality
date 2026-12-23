/-
Noise.lean — item 4 of the seven-results run (R30): noise thresholds of the W(2n−1,2) line–point game.

Model (Bodor–Homa–Naszvadi–Koniorczyk, arXiv 2612.12092, Prop. 2; re-derived on paper): the players share n Werner
pairs of fidelity F and play the Pauli strategy; Bob's bit agrees with Alice's with probability (1 + η^{wt p})/2,
η = (4F − 1)/3, so the winning probability is
      S_Q(n, F) = 1/2 + ((4F)ⁿ − 1)/(2(4ⁿ − 1)).
The classical value is 1 − ρ/3 (`Game.classicalValue_eq`). This file proves the threshold algebra in Lean:
  * `certifies_iff`    : S_Q > 1 − ρ/3  ⇔  (4F)ⁿ > 1 + (4ⁿ − 1)(1 − 2ρ/3).
  * `certifies_W`      : with the rate (N ≥ 7): (4F)ⁿ > 1 + (4ⁿ − 1)(2/3 + 2/(3√2ⁿ)) suffices, and
                         (4F)ⁿ > 1 + (4ⁿ − 1)(2/3 + 0.17/√2ⁿ) is necessary.
  * `threshold_W4`     : n = 4 exactly (ρ₄ = 5/17): certifies ⇔ (4F)⁴ > 206, i.e. F > 206^{1/4}/4 ≈ 0.9471.
  * `parity_noise`     : the single-system parity test with measurement visibility η per observable certifies
                         iff η³ > 1 − 2ρ; for W this is η³ > 2·(1/2 − ρ_n) ∈ [0.51, 2]·2^{−n/2}.
-/
import PauliContextuality.Barrier
import PauliContextuality.PhaseStates

namespace PauliCtx.Spectral

/-- quantum winning probability of the line–point game of W(2n−1,2) with n Werner pairs of fidelity F -/
noncomputable def SQ (n : ℕ) (F : ℝ) : ℝ := 1 / 2 + ((4 * F) ^ n - 1) / (2 * (4 ^ n - 1))

theorem certifies_iff (n : ℕ) (hn : 1 ≤ n) (F ρ : ℝ) :
    1 - ρ / 3 < SQ n F ↔ 1 + (4 ^ n - 1) * (1 - 2 * ρ / 3) < (4 * F) ^ n := by
  have h4 : (1 : ℝ) < 4 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < 2 * (4 ^ n - 1) := by linarith
  unfold SQ
  constructor
  · intro h
    have : (1 / 2 - ρ / 3) * (2 * (4 ^ n - 1)) < (4 * F) ^ n - 1 := by
      have := (lt_div_iff₀ hpos).1 (by linarith : 1 / 2 - ρ / 3 < ((4 * F) ^ n - 1) / (2 * (4 ^ n - 1)))
      linarith
    nlinarith
  · intro h
    have : 1 / 2 - ρ / 3 < ((4 * F) ^ n - 1) / (2 * (4 ^ n - 1)) := by
      rw [lt_div_iff₀ hpos]; nlinarith
    linarith

/-- **Two-sided threshold for every n ≥ 7** (from the rate 0.255·2^{−n/2} ≤ 1/2 − ρ_n ≤ 2^{−n/2}). -/
theorem certifies_W (n : ℕ) (hn : 7 ≤ n) (F : ℝ) :
    (1 + (4 ^ n - 1) * (2 / 3 + 2 / (3 * Real.sqrt (2 ^ n))) < (4 * F) ^ n → 1 - rho n / 3 < SQ n F) ∧
    (1 - rho n / 3 < SQ n F → 1 + (4 ^ n - 1) * (2 / 3 + 17 / 100 / Real.sqrt (2 ^ n)) < (4 * F) ^ n) := by
  obtain ⟨hlo, hhi⟩ := rate_explicit hn
  have h4 : (1 : ℝ) < 4 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  have e1 : 2 / (3 * Real.sqrt (2 ^ n)) = 2 / 3 * (1 / Real.sqrt (2 ^ n)) := by field_simp
  have e2 : 17 / 100 / Real.sqrt (2 ^ n) ≤ 2 / 3 * (255 / 1000 / Real.sqrt (2 ^ n)) := by
    rw [div_le_iff₀ hs]; field_simp; norm_num
  constructor
  · intro h
    rw [certifies_iff n (by omega)]
    have : 1 - 2 * rho n / 3 ≤ 2 / 3 + 2 / (3 * Real.sqrt (2 ^ n)) := by rw [e1]; linarith
    nlinarith
  · intro h
    rw [certifies_iff n (by omega)] at h
    have : 2 / 3 + 17 / 100 / Real.sqrt (2 ^ n) ≤ 1 - 2 * rho n / 3 := by linarith
    nlinarith

/-- **n = 4, exact:** the W(7,2) game certifies nonlocality iff (4F)⁴ > 206. -/
theorem threshold_W4 (F : ℝ) : 1 - rho 4 / 3 < SQ 4 F ↔ 206 < (4 * F) ^ 4 := by
  rw [certifies_iff 4 (by norm_num), rho4_eq]; norm_num

/-- **Parity test with noisy measurements.** If every observable is read with visibility η (outcome flipped
with probability (1 − η)/2, independently), each context correlator is multiplied by η³, so the parity sum is
η³·|L| against the noncontextual bound |L| − 2·deg; it certifies iff η³ > 1 − 2ρ. -/
theorem parity_noise (L D η : ℝ) (hL : 0 < L) : L - 2 * D < η ^ 3 * L ↔ 1 - 2 * (D / L) < η ^ 3 := by
  have e : 1 - 2 * (D / L) = (L - 2 * D) / L := by field_simp
  rw [e, div_lt_iff₀ hL]

end PauliCtx.Spectral
