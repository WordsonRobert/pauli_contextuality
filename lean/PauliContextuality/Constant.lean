/-
Constant.lean — item 7 of the seven-results run (R32): what can be said about κ_N = (1/2 − ρ_N)·2^{N/2}.

  * `kappa_le_of_magic` : a bound Σ_{P≠I}|⟨P⟩| ≤ c‖v‖² for all N-qubit states gives κ_N ≤ √d·B(c)/(12 d |L_N|).
  * `kappa_ge_of_state` : any state with s = Σ_{P≠I}|⟨P⟩|/‖v‖² gives κ_N ≥ √d·(s³ − (F − s²)^{3/2})/(12 d |L_N|).
    So κ_N is pinned between φ(λ_N) and λ_N (up to factors → 1), λ_N = normalised maximal stabiliser norm:
    κ_N → 1 iff N-qubit states become asymptotically Pauli-flat.
  * exact small values: κ₂ = 3/5, κ₃ = (3/5)√2 ≈ 0.849, κ₄ = 14/17 ≈ 0.824, and 0.78 ≤ κ₅ ≤ 0.956;
    `kappa_not_mono`: κ₂ < κ₃ > κ₄, so the sequence is not monotone.
-/
import PauliContextuality.MagicExact
import PauliContextuality.SectionTransfer

open Matrix Complex Finset

namespace PauliCtx.Spectral

open Config

noncomputable def kappa (N : ℕ) : ℝ := (1 / 2 - rho N) * Real.sqrt (2 ^ N)

/-- **upper side:** a uniform stabiliser-norm bound gives an upper bound on κ_N. -/
theorem kappa_le_of_magic (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (hc0 : 0 < c)
    (hc : ∀ v : Bas N → ℂ, ∑ a ∈ Wpts N, |ev v a| ≤ c * ∑ i, Complex.normSq (v i)) :
    kappa N ≤ Real.sqrt (2 ^ N) * (Bfun (2 ^ N * (Wpts N).card) (2 ^ N) c / (12 * 2 ^ N)) / (W N).lines.card := by
  have h := deg_of_magic (Wpts N) (zero_not_mem_W N) c hc0 hc
  change ((W N).lines.card : ℝ) / 2 - _ ≤ (W N).deg at h
  have hL : (0 : ℝ) < (W N).lines.card := by
    have := lines_W N (by omega)
    have h16 : 16 ≤ 4 ^ N := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have : 0 < (W N).lines.card := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.1 h0] at this
      have : 0 < (4 ^ N - 1) * (4 ^ N - 4) := Nat.mul_pos (by omega) (by omega)
      omega
    exact_mod_cast this
  have hs : 0 ≤ Real.sqrt ((2 : ℝ) ^ N) := Real.sqrt_nonneg _
  unfold kappa rho
  rw [le_div_iff₀ hL]
  have e : (1 / 2 - ((W N).deg : ℝ) / (W N).lines.card) * Real.sqrt (2 ^ N) * (W N).lines.card =
      Real.sqrt (2 ^ N) * (((W N).lines.card : ℝ) / 2 - (W N).deg) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hs

/-- **lower side:** every state gives a lower bound on κ_N through its sign pattern. -/
theorem kappa_ge_of_state (N : ℕ) (hN : 2 ≤ N) (v : Bas N → ℂ) (hv : v ≠ 0) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s * ∑ i, Complex.normSq (v i) ≤ ∑ a ∈ Wpts N, |ev v a|) :
    Real.sqrt (2 ^ N) * ((s ^ 3 - p32 (2 ^ N * (Wpts N).card - s ^ 2)) / (12 * 2 ^ N)) / (W N).lines.card ≤
      kappa N := by
  set M := Mg (Wpts N) (gOf (signOf v))
  have hR : s * ∑ i, Complex.normSq (v i) ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by rw [quad_signOf]; exact hs
  have hcub := cube_trace_lower M (Mg_hermitian _ _) v hv s hs0 hR
  have htr2 : (M * M).trace.re = 2 ^ N * (Wpts N).card := by
    rw [trace_Mg_sq _ _ (gOf_pm _)]
    rw [show ((2 : ℂ) ^ N * ((Wpts N).card : ℂ)) = (((2 : ℝ) ^ N * (Wpts N).card : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [htr2] at hcub
  have htc := trace_cube_viol (Wpts N) (zero_not_mem_W N) (signOf v)
  have hre : (M * M * M).trace.re = 2 ^ N * (6 * (W N).lines.card - 12 * ((W N).violated (signOf v)).card) := by
    change (Mg (Wpts N) (gOf (signOf v)) * Mg (Wpts N) (gOf (signOf v)) * Mg (Wpts N) (gOf (signOf v))).trace.re = _
    rw [htc]
    rw [show ((2 : ℂ) ^ N * (6 * ((configX (Wpts N) (zero_not_mem_W N)).lines.card : ℂ) -
        12 * ((configX (Wpts N) (zero_not_mem_W N)).violated (signOf v)).card)) =
        (((2 : ℝ) ^ N * (6 * ((W N).lines.card : ℝ) - 12 * ((W N).violated (signOf v)).card) : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re]
  rw [hre] at hcub
  have hdeg : ((W N).deg : ℝ) ≤ ((W N).violated (signOf v)).card := by exact_mod_cast (W N).deg_le _
  have hL : (0 : ℝ) < (W N).lines.card := by
    have := lines_W N (by omega)
    have h16 : 16 ≤ 4 ^ N := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have : 0 < (W N).lines.card := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.1 h0] at this
      have : 0 < (4 ^ N - 1) * (4 ^ N - 4) := Nat.mul_pos (by omega) (by omega)
      omega
    exact_mod_cast this
  have hd : (0 : ℝ) < 2 ^ N := by positivity
  have hsq : 0 ≤ Real.sqrt ((2 : ℝ) ^ N) := Real.sqrt_nonneg _
  unfold kappa rho
  rw [div_le_iff₀ hL]
  have e : (1 / 2 - ((W N).deg : ℝ) / (W N).lines.card) * Real.sqrt (2 ^ N) * (W N).lines.card =
      Real.sqrt (2 ^ N) * (((W N).lines.card : ℝ) / 2 - (W N).deg) := by field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hsq
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### small values -/

theorem rho3_eq : rho 3 = 1 / 5 := by
  unfold rho; rw [W5_eq_63, card_lines_W3]; norm_num

theorem rho2_eq : rho 2 = 1 / 5 := by rw [rho_chain.1, rho3_eq]

theorem kappa2_eq : kappa 2 = 3 / 5 := by
  unfold kappa; rw [rho2_eq, show ((2 : ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

theorem kappa3_eq : kappa 3 = 3 / 5 * Real.sqrt 2 := by
  unfold kappa; rw [rho3_eq, show ((2 : ℝ) ^ 3) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]; ring

theorem kappa4_eq' : kappa 4 = 14 / 17 := kappa4_eq

/-- κ is not monotone: κ₂ < κ₃ and κ₄ < κ₃. -/
theorem kappa_not_mono : kappa 2 < kappa 3 ∧ kappa 4 < kappa 3 := by
  rw [kappa2_eq, kappa3_eq, kappa4_eq']
  have h : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> nlinarith

theorem card_lines_W5' : (W 5).lines.card = 86955 := by
  have := lines_W 5 (by norm_num); norm_num at this; omega

theorem kappa5_bracket : 78 / 100 ≤ kappa 5 ∧ kappa 5 ≤ 956 / 1000 := by
  have hlo := SectionSquare.W9_ge_sq
  have hhi := W9_le_31479
  have hL := card_lines_W5'
  have h32 : Real.sqrt ((2 : ℝ) ^ 5) = 4 * Real.sqrt 2 := by
    rw [show ((2 : ℝ) ^ 5) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs1 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [show (1.41421 : ℝ) = Real.sqrt (1.41421 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 1.41422 := by
    rw [show (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : (28791 : ℝ) / 86955 ≤ rho 5 := by
    unfold rho; rw [hL]; push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by norm_num)
  have hr2 : rho 5 ≤ (31479 : ℝ) / 86955 := by
    unfold rho; rw [hL]; push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) (by norm_num)
  unfold kappa
  rw [h32]
  set r := rho 5
  set t := Real.sqrt 2
  constructor
  · have ha : (0.1379 : ℝ) ≤ 1 / 2 - r := by norm_num at hr2 ⊢; linarith
    have : (0.1379 : ℝ) * (4 * 1.41421) ≤ (1 / 2 - r) * (4 * t) :=
      mul_le_mul ha (by linarith) (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  · have ha : 1 / 2 - r ≤ (0.1689 : ℝ) := by norm_num at hr1 ⊢; linarith
    have hpos : 0 ≤ 1 / 2 - r := by norm_num at hr2 ⊢; linarith
    have : (1 / 2 - r) * (4 * t) ≤ 0.1689 * (4 * 1.41422) :=
      mul_le_mul ha (by linarith) (by positivity) (by norm_num)
    norm_num at this ⊢; linarith

end PauliCtx.Spectral
