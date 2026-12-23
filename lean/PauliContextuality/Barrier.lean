/-
Barrier.lean — item 1 of the seven-results run (R28): the k-qubit barrier.

  * `sub_deg_le_rho` : every sub-configuration S ⊆ W(2M−1,2) has deg S ≤ ρ_M·|L(S)|.
  * `k_qubit_barrier`: if every member of a fractional packing (any weighted average of local witnesses) of a
                       configuration C is isomorphic to a sub-configuration on at most k qubits, the packing value
                       is at most ρ_k·|L(C)|. (k = 3 is the paper's three-qubit barrier, ρ₃ = 1/5.)
  * `rho4_eq`        : ρ₄ = 5/17 (from deg W(7,2) = 1575, R24), so the 4-qubit barrier is explicit.
-/
import PauliContextuality.Packing
import PauliContextuality.YeBridge

namespace PauliCtx.Spectral

open Config

theorem sub_deg_le_rho (M : ℕ) (L : Finset (Finset (V M))) (hL : L ⊆ (W M).lines) :
    (((W M).sub L hL).deg : ℝ) ≤ rho M * L.card := by
  have h := rho_max L hL
  rcases Nat.eq_zero_or_pos (W M).lines.card with h0 | hpos
  · have hL0 : L = ∅ := by
      rw [Finset.card_eq_zero] at h0; rw [h0] at hL; exact Finset.subset_empty.1 hL
    subst hL0
    have := deg_le_half ((W M).sub ∅ hL)
    have hc : ((W M).sub ∅ hL).lines.card = 0 := by simp [Config.sub]
    rw [hc] at this
    have : ((W M).sub ∅ hL).deg = 0 := by omega
    rw [this]; simp
  · unfold rho
    have hp : (0 : ℝ) < (W M).lines.card := by exact_mod_cast hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    have : ((W M).lines.card * ((W M).sub L hL).deg : ℝ) ≤ L.card * (W M).deg := by exact_mod_cast h
    linarith

/-- **k-qubit barrier.** Averaging (fractional packing) of witnesses that live on at most k qubits never
certifies more than ρ_k·|L(C)| violated lines. -/
theorem k_qubit_barrier {α : Type} [Fintype α] [DecidableEq α] {ι : Type} [Fintype ι]
    (C : Config α) (fam : ι → Finset (Finset α)) (hsub : ∀ i, fam i ⊆ C.lines) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hpack : ∀ l ∈ C.lines, ∑ i ∈ Finset.univ.filter (fun i => l ∈ fam i), w i ≤ 1) (d : ι → ℕ) (k : ℕ)
    (hemb : ∀ i, ∃ M ≤ k, ∃ L' : Finset (Finset (V M)), ∃ h : L' ⊆ (W M).lines,
      L'.card = (fam i).card ∧ d i ≤ ((W M).sub L' h).deg) :
    ∑ i, w i * d i ≤ rho k * C.lines.card := by
  refine packing_le_ratio C fam hsub w hw hpack d (rho k) (rho_nonneg k) fun i => ?_
  obtain ⟨M, hM, L', h, hc, hd⟩ := hemb i
  have h1 := sub_deg_le_rho M L' h
  have h2 : rho M ≤ rho k := rho_mono hM
  rw [← hc]
  calc (d i : ℝ) ≤ ((W M).sub L' h).deg := by exact_mod_cast hd
    _ ≤ rho M * L'.card := h1
    _ ≤ rho k * L'.card := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem lines_W4 : (W 4).lines.card = 5355 := by
  have := lines_W 4 (by norm_num); norm_num at this; omega

theorem rho4_eq : rho 4 = 5 / 17 := by
  unfold rho
  rw [SectionSquare.W7_eq_1575, lines_W4]; norm_num

/-- the rate constant at N = 4 is exactly 14/17. -/
theorem kappa4_eq : (1 / 2 - rho 4) * Real.sqrt (2 ^ 4) = 14 / 17 := by
  rw [rho4_eq, show ((2 : ℝ) ^ 4) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

end PauliCtx.Spectral
