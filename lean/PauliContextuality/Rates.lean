/-
Rates.lean — item 2 of the seven-results run (R29): the two-sided rate for W, Q⁺ and Q⁻.

  * `ratio_le_rho`  : every induced configuration X ⊆ W(2N−1,2) has deg X/|L_X| ≤ ρ_N (transfer).
  * `deficit_lower_sub` : hence 1/2 − deg X/|L_X| ≥ 0.255·2^{−N/2} for N ≥ 7 — for both quadric families
                       (the paper's open problem 7 follows from transfer alone).
  * `lines_QPs`     : 48·|L(Q⁺(2n−1,2))| = (4ⁿ + 2ⁿ − 2)(4ⁿ + 2·2ⁿ − 8).
  * `QPs_ratio_ge`  : deg Q⁺(2n−1,2)/|L| ≥ ρ_{n−1} (sections, R22), so 1/2 − ρ(Q⁺) ≤ √2·2^{−n/2}.
  * `rate_three`    : the headline: for N ≥ 8, all three families on N qubits satisfy
                       0.255·2^{−N/2} ≤ 1/2 − ρ ≤ c·2^{−N/2}, with c = 1 (W, Q⁻) and c = √2 (Q⁺).
-/
import PauliContextuality.SectionQSecGen
import PauliContextuality.SectionRateMain
import PauliContextuality.PhaseStates
import PauliContextuality.SectionTransfer

namespace PauliCtx.SectionSquare

open Spectral Config

variable {N : ℕ}

/-- **Transfer to the full space.** -/
theorem ratio_le_rho (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (hX : X ⊆ Wpts N)
    (hL : 0 < (configX X h0).lines.card) :
    ((configX X h0).deg : ℝ) / (configX X h0).lines.card ≤ rho N := by
  have hsub := configX_lines_mono h0 (zero_not_mem_W N) hX
  have h := rho_max _ hsub
  have hdeg := deg_sub_configX h0 (zero_not_mem_W N) hX
  change (W N).lines.card * ((W N).sub _ hsub).deg ≤ _ at h
  rw [show ((W N).sub _ hsub).deg = (configX X h0).deg from hdeg] at h
  have hLX : (0 : ℝ) < (configX X h0).lines.card := by exact_mod_cast hL
  have hLW : 0 < (W N).lines.card := lt_of_lt_of_le hL (Finset.card_le_card hsub)
  have hLW' : (0 : ℝ) < (W N).lines.card := by exact_mod_cast hLW
  unfold rho
  rw [div_le_div_iff₀ hLX hLW']
  have : ((W N).lines.card * (configX X h0).deg : ℝ) ≤ (configX X h0).lines.card * (W N).deg := by
    exact_mod_cast h
  linarith

/-- **Lower deficit for every sub-geometry, in particular both quadrics** (N ≥ 7). -/
theorem deficit_lower_sub (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (hX : X ⊆ Wpts N)
    (hL : 0 < (configX X h0).lines.card) (hN : 7 ≤ N) :
    255 / 1000 / Real.sqrt (2 ^ N) ≤ 1 / 2 - ((configX X h0).deg : ℝ) / (configX X h0).lines.card := by
  have h1 := (rate_explicit hN).1
  have h2 := ratio_le_rho X h0 hX hL
  linarith

/-! ### lines of the hyperbolic quadric -/

theorem four_card_00 {α : Type*} (S : Finset α) (f g : α → F) :
    4 * ((S.filter (fun x => f x = 0 ∧ g x = 0)).card : ℤ) =
      ∑ x ∈ S, (1 + pm (f x) + pm (g x) + pm (f x + g x)) := by
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = a; generalize g x = b; revert a b; decide

theorem two_card_zero {α : Type*} (S : Finset α) (f : α → F) :
    2 * ((S.filter (fun x => f x = 0)).card : ℤ) = ∑ x ∈ S, (1 + pm (f x)) := by
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = a; revert a; decide

/-- singular vectors orthogonal to a singular vector `a ≠ 0`: `4·# = 4ⁿ + 2·2ⁿ` (0 and a included). -/
theorem four_card_sing_perp {a : V N} (ha : a ∈ QPs N) :
    4 * ((Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card : ℤ) =
      4 ^ N + 2 * 2 ^ N := by
  simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [four_card_00, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_one_V,
    gauss0, orth0 ha.1, gaussG, ha.2]
  have : pm 0 = 1 := rfl
  rw [this]; ring

theorem two_card_QPs (N : ℕ) : 2 * ((QPs N).card : ℤ) = 4 ^ N + 2 ^ N - 2 := by
  have h := two_card_zero (Finset.univ : Finset (V N)) qplus
  rw [Finset.sum_add_distrib, sum_one_V, gauss0] at h
  have e : (Finset.univ.filter (fun x : V N => qplus x = 0)) = insert 0 (QPs N) := by
    ext x; by_cases hx : x = 0 <;> simp [QPs, hx, qplus_zero_gen]
  rw [e, Finset.card_insert_of_notMem (zero_notin_QPs N)] at h
  push_cast at h; linarith

/-- the inner count: for `a ∈ Q⁺`, `#{b ∈ Q⁺ : ω(a,b) = 0, a + b ∈ Q⁺}` = `#{q b = 0, ω(a,b) = 0} − 2`. -/
theorem inner_QPs {a : V N} (ha : a ∈ QPs N) :
    4 * (((QPs N).filter (fun b => omega a b = 0 ∧ a + b ∈ QPs N)).card : ℤ) = 4 ^ N + 2 * 2 ^ N - 8 := by
  have ha' := ha
  simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
  have e : (QPs N).filter (fun b => omega a b = 0 ∧ a + b ∈ QPs N) =
      ((Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).erase 0).erase a := by
    ext b
    simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hb0, hbq⟩, hω, hab0, -⟩
      refine ⟨fun h => hab0 (by rw [h]; exact add_self_V a), hb0, hbq, hω⟩
    · rintro ⟨hba, hb0, hbq, hω⟩
      refine ⟨⟨hb0, hbq⟩, hω, fun h => hba ?_, ?_⟩
      · calc b = a + (a + b) := by rw [← add_assoc, add_self_V, zero_add]
          _ = a := by rw [h, add_zero]
      · rw [qplus_add, ha'.2, hbq, hω]; rfl
  have hmem0 : (0 : V N) ∈ Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0) := by
    simp [qplus_zero_gen, omega]
  have hmema : a ∈ (Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ha'.1, ha'.2, omega_self a⟩
  rw [e, Finset.card_erase_of_mem hmema, Finset.card_erase_of_mem hmem0]
  have h4 := four_card_sing_perp ha
  have hc : 2 ≤ (Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card := by
    have := Finset.card_le_card (Finset.insert_subset hmem0
      (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hmema)))
    rw [Finset.card_pair (Ne.symm ha'.1)] at this; exact this
  have hk : ((Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card - 1 - 1 : ℕ) + 2 =
      (Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card := by omega
  have hk' : (((Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card - 1 - 1 : ℕ) : ℤ) + 2 =
      (Finset.univ.filter (fun x : V N => qplus x = 0 ∧ omega a x = 0)).card := by exact_mod_cast hk
  linarith

theorem lines_QPs (N : ℕ) :
    48 * ((configX (QPs N) (zero_notin_QPs N)).lines.card : ℤ) =
      (4 ^ N + 2 ^ N - 2) * (4 ^ N + 2 * 2 ^ N - 8) := by
  have h6 := six_mul_card (QPs N) (zero_notin_QPs N)
  have hOP : ((OP (QPs N)).card : ℤ) = ∑ a ∈ QPs N, (((QPs N).filter
      (fun b => omega a b = 0 ∧ a + b ∈ QPs N)).card : ℤ) := by
    unfold OP
    rw [Finset.card_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]; push_cast; rfl
  have hsum : 4 * ∑ a ∈ QPs N, (((QPs N).filter
      (fun b => omega a b = 0 ∧ a + b ∈ QPs N)).card : ℤ) = (QPs N).card * (4 ^ N + 2 * 2 ^ N - 8) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a ha => inner_QPs ha, Finset.sum_const, nsmul_eq_mul]
  have h2 := two_card_QPs N
  have h6' : ((OP (QPs N)).card : ℤ) = 6 * (configX (QPs N) (zero_notin_QPs N)).lines.card := by
    exact_mod_cast h6
  linear_combination (-8 : ℤ) * h6' + 8 * hOP + 2 * hsum + (4 ^ N + 2 * 2 ^ N - 8) * h2

theorem lines_QPs_pos (N : ℕ) (hN : 2 ≤ N) : 0 < (configX (QPs N) (zero_notin_QPs N)).lines.card := by
  have h := lines_QPs N
  have h4 : (16 : ℤ) ≤ 4 ^ N := by
    calc (16 : ℤ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have h2 : (0 : ℤ) ≤ 2 ^ N := by positivity
  by_contra h0; push Not at h0
  have : ((configX (QPs N) (zero_notin_QPs N)).lines.card : ℤ) = 0 := by exact_mod_cast Nat.le_zero.1 h0
  rw [this] at h; nlinarith

/-- **Q⁺ dominates the symplectic space one qubit down:** ρ_{M+2} ≤ deg Q⁺(2M+5,2)/|L|. -/
theorem QPs_ratio_ge (M : ℕ) :
    rho (M + 2) ≤ ((configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).deg : ℝ) /
      (configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).lines.card := by
  have hsec := QPs_sec_gen M
  set k : ℝ := (2 : ℝ) ^ M with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  have h4M : (4 : ℝ) ^ M = k ^ 2 := by rw [hk, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hT : ((32 * 4 ^ M - 4 * 2 ^ M : ℕ) : ℝ) = 32 * k ^ 2 - 4 * k := by
    rw [Nat.cast_sub (by
      have : 2 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by norm_num) M
      omega)]
    push_cast; rw [h4M]
  have hc : ((8 * 4 ^ M - 4 * 2 ^ M : ℕ) : ℝ) = 8 * k ^ 2 - 4 * k := by
    rw [Nat.cast_sub (by
      have : 2 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by norm_num) M
      omega)]
    push_cast; rw [h4M]
  have hsecR : (32 * k ^ 2 - 4 * k) * ((W (M + 2)).deg : ℝ) ≤
      (8 * k ^ 2 - 4 * k) * (configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).deg := by
    rw [← hT, ← hc]; exact_mod_cast hsec
  have hLQ : 48 * ((configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).lines.card : ℝ) =
      (64 * k ^ 2 + 8 * k - 2) * (64 * k ^ 2 + 16 * k - 8) := by
    have := lines_QPs (M + 2 + 1)
    have e1 : (4 : ℤ) ^ (M + 2 + 1) = 64 * 4 ^ M := by ring
    have e2 : (2 : ℤ) ^ (M + 2 + 1) = 8 * 2 ^ M := by ring
    rw [e1, e2] at this
    have := congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at this; rw [h4M, ← hk] at this; rw [this]; ring
  have hLW : 12 * ((W (M + 2)).lines.card : ℝ) = (16 * k ^ 2 - 1) * (16 * k ^ 2 - 4) := by
    have h := lines_W (M + 2) (by omega)
    have h16 : 4 ≤ 4 ^ (M + 2) := by
      calc 4 ≤ 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := congrArg (fun z : ℕ => (z : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this
    rw [show (4 : ℝ) ^ (M + 2) = 16 * 4 ^ M by ring, h4M] at this
    linarith
  have hLQp : (0 : ℝ) < (configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).lines.card := by
    exact_mod_cast lines_QPs_pos _ (by omega)
  have hLWp : (0 : ℝ) < (W (M + 2)).lines.card := by
    have : (0 : ℝ) < (16 * k ^ 2 - 1) * (16 * k ^ 2 - 4) := by nlinarith
    linarith
  unfold rho
  rw [div_le_div_iff₀ hLWp hLQp]
  -- c·L_Q = T·L_W
  have hcl : (8 * k ^ 2 - 4 * k) * ((configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).lines.card : ℝ) =
      (32 * k ^ 2 - 4 * k) * (W (M + 2)).lines.card := by
    nlinarith [hLQ, hLW]
  have hTp : 0 < 32 * k ^ 2 - 4 * k := by nlinarith
  have hcp : 0 < 8 * k ^ 2 - 4 * k := by nlinarith
  set dW : ℝ := ((W (M + 2)).deg : ℝ)
  set dQ : ℝ := ((configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).deg : ℝ)
  set LQ : ℝ := ((configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).lines.card : ℝ)
  set LW : ℝ := ((W (M + 2)).lines.card : ℝ)
  -- dW·LQ·c ≤ ... : multiply hsecR by LQ and use hcl
  have h1 : (32 * k ^ 2 - 4 * k) * dW * LQ ≤ (8 * k ^ 2 - 4 * k) * dQ * LQ :=
    mul_le_mul_of_nonneg_right hsecR hLQp.le
  have h2 : (8 * k ^ 2 - 4 * k) * dQ * LQ = (32 * k ^ 2 - 4 * k) * dQ * LW := by
    rw [mul_right_comm, hcl]; ring
  have h3 : (32 * k ^ 2 - 4 * k) * (dW * LQ) ≤ (32 * k ^ 2 - 4 * k) * (dQ * LW) := by nlinarith
  exact le_of_mul_le_mul_left h3 hTp

/-- **Headline rate.** For n ≥ 8 qubits, each of W(2n−1,2), Q⁻(2n−1,2) and Q⁺(2n−1,2) has
0.255·2^{−n/2} ≤ 1/2 − deg/|L| ≤ c·2^{−n/2}, with c = 1 for W and Q⁻ and c = √2 for Q⁺. -/
theorem rate_three (M : ℕ) (hM : 5 ≤ M) :
    let n := M + 2 + 1
    let dPlus := ((configX (QPs n) (zero_notin_QPs n)).deg : ℝ) / (configX (QPs n) (zero_notin_QPs n)).lines.card
    let dMinus := ((configX (QMs (M + 2)) zero_notin_QMs).deg : ℝ) / (configX (QMs (M + 2)) zero_notin_QMs).lines.card
    (255 / 1000 / Real.sqrt (2 ^ n) ≤ 1 / 2 - rho n ∧ 1 / 2 - rho n ≤ 1 / Real.sqrt (2 ^ n)) ∧
    (255 / 1000 / Real.sqrt (2 ^ n) ≤ 1 / 2 - dMinus ∧ 1 / 2 - dMinus ≤ 1 / Real.sqrt (2 ^ n)) ∧
    (255 / 1000 / Real.sqrt (2 ^ n) ≤ 1 / 2 - dPlus ∧ 1 / 2 - dPlus ≤ Real.sqrt 2 / Real.sqrt (2 ^ n)) := by
  intro n dPlus dMinus
  have hn : 7 ≤ n := by omega
  refine ⟨rate_explicit hn, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hL : 0 < (configX (QMs (M + 2)) zero_notin_QMs).lines.card := by
      have := lines_QMs (N := M + 2) (by omega)
      have h4 : 16 ≤ 4 ^ (M + 2) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_contra h0; push Not at h0; rw [Nat.le_zero.1 h0] at this
      have : 0 < (4 ^ (M + 2) - 1) * (4 ^ (M + 2) - 4) := Nat.mul_pos (by omega) (by omega)
      omega
    exact deficit_lower_sub (QMs (M + 2)) zero_notin_QMs (QMs_sub_W (M + 2)) hL hn
  · have hL : 0 < (configX (QMs (M + 2)) zero_notin_QMs).lines.card := by
      have := lines_QMs (N := M + 2) (by omega)
      have h4 : 16 ≤ 4 ^ (M + 2) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      by_contra h0; push Not at h0; rw [Nat.le_zero.1 h0] at this
      have : 0 < (4 ^ (M + 2) - 1) * (4 ^ (M + 2) - 4) := Nat.mul_pos (by omega) (by omega)
      omega
    have := QMs_ratio (N := M + 2) (by omega) hL
    simp only [dMinus]; linarith
  · exact deficit_lower_sub (QPs n) (zero_notin_QPs n) (QPs_sub_W n) (lines_QPs_pos n (by omega)) hn
  · have h1 := QPs_ratio_ge M
    have h2 := W_lower (M + 2) (by omega)
    unfold rho at h1
    have hs : Real.sqrt (2 ^ n) = Real.sqrt 2 * Real.sqrt (2 ^ (M + 2)) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; simp only [n]; ring
    have hpos : 0 < Real.sqrt (2 ^ (M + 2)) := Real.sqrt_pos.2 (by positivity)
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have e : Real.sqrt 2 / Real.sqrt (2 ^ n) = 1 / Real.sqrt (2 ^ (M + 2)) := by
      rw [hs]; field_simp
    simp only [dPlus]; rw [e]; linarith

end PauliCtx.SectionSquare
