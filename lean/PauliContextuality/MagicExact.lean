/-
MagicExact.lean — item 5 (R26): degree lower bounds ⇔ upper bounds on the maximal restricted Pauli ℓ1 norm.

  For an induced configuration X on N qubits write `Σ_X(v) = Σ_{a∈X} |⟨v|P_a|v⟩|` (restricted stabiliser norm).
  * `quad_Mg'`, `quad_signOf`: ⟨v|M_g|v⟩ = Σ g(a)⟨P_a⟩, and for the sign pattern of v it is Σ_X(v).
  * `valid_of_magic`  (magic ⇒ degree): if Σ_X(v) ≤ c‖v‖² for all v then c is valid, so
                         deg X ≥ |L|/2 − B(c)/(12d)                              (`deg_of_magic`).
  * `magic_of_deg`    (degree ⇒ magic): if deg X ≥ D₀ then every v has a top eigenvalue E ≥ Σ_X(v)/‖v‖² of
                         M_{sign(v)} with E³ + (2ν+μ)(F−E²) + (ν²+2νμ)E + (d−1)ν²μ ≤ d(6|L| − 12D₀)
                         whenever every x with (E + x)² ≤ (d − 2)(F − E² − x²) has x ≥ μ.
  * `stabnorm_W4_le`  : every 4-qubit state has Σ_{P≠I} |⟨P⟩| ≤ 21 + 16√6 (from deg W(7,2) = 1575).
  * `stabnorm_QP9_le` : every 5-qubit state has Σ_{a∈Q⁺(9,2)} |⟨P_a⟩| ≤ 45 + 56√2 (from deg Q⁺(9,2) = 6975).
-/
import PauliContextuality.MagicLink
import PauliContextuality.Barrier
import PauliContextuality.Tight

open Matrix Complex Finset
open scoped ComplexOrder

namespace PauliCtx.Spectral

open Config

variable {N : ℕ}

theorem quad_Mg' (X : Finset (V N)) (g : V N → ℤ) (v : Bas N → ℂ) :
    (star v ⬝ᵥ (Mg X g *ᵥ v)).re = ∑ a ∈ X, (g a : ℝ) * ev v a := by
  unfold Mg
  rw [sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp [ev, Complex.mul_re]

theorem gOf_signOf_abs (v : Bas N → ℂ) (a : V N) : (gOf (signOf v) a : ℝ) * ev v a = |ev v a| := by
  unfold gOf signOf pm
  by_cases h0 : 0 ≤ ev v a
  · rw [if_pos h0, if_pos rfl, abs_of_nonneg h0]; simp
  · rw [if_neg h0, if_neg one_ne_zero, abs_of_neg (not_le.1 h0)]; simp

theorem quad_signOf (X : Finset (V N)) (v : Bas N → ℂ) :
    (star v ⬝ᵥ (Mg X (gOf (signOf v)) *ᵥ v)).re = ∑ a ∈ X, |ev v a| := by
  rw [quad_Mg']; exact Finset.sum_congr rfl fun a _ => gOf_signOf_abs v a

theorem normSq_sum_nonneg (v : Bas N → ℂ) : 0 ≤ ∑ i, Complex.normSq (v i) :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- **magic ⇒ validity.** A uniform bound on the restricted stabiliser norm is a valid Λ. -/
theorem valid_of_magic (X : Finset (V N)) (c : ℝ)
    (hc : ∀ v : Bas N → ℂ, ∑ a ∈ X, |ev v a| ≤ c * ∑ i, Complex.normSq (v i)) : ValidΛ X c := by
  intro g hg
  have hH : ((c : ℂ) • (1 : Matrix (Bas N) (Bas N) ℂ) - Mg X g).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sub, (Mg_hermitian X g).eq, conjTranspose_smul, conjTranspose_one]
    simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [← quad_real _ hH v]
  apply Complex.zero_le_real.2
  have hsplit : (star v ⬝ᵥ (((c : ℂ) • (1 : Matrix (Bas N) (Bas N) ℂ) - Mg X g) *ᵥ v)).re =
      c * ∑ i, Complex.normSq (v i) - ∑ a ∈ X, (g a : ℝ) * ev v a := by
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, one_mulVec, dotProduct_smul, quad_Mg']
    congr 1
    have := norm2_eq v
    simp only [ev, P_zero, one_mulVec] at this
    rw [smul_eq_mul, Complex.re_ofReal_mul, this]
  rw [hsplit, sub_nonneg]
  have h1 : ∑ a ∈ X, (g a : ℝ) * ev v a ≤ ∑ a ∈ X, |ev v a| := by
    refine Finset.sum_le_sum fun a _ => ?_
    rcases hg a with h | h <;> simp [h, le_abs_self, neg_le_abs]
  linarith [hc v]

/-- **magic ⇒ degree.** -/
theorem deg_of_magic (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (c : ℝ) (hc0 : 0 < c)
    (hc : ∀ v : Bas N → ℂ, ∑ a ∈ X, |ev v a| ≤ c * ∑ i, Complex.normSq (v i)) :
    ((configX X h0).lines.card : ℝ) / 2 - Bfun (2 ^ N * X.card) (2 ^ N) c / (12 * 2 ^ N) ≤
      (configX X h0).deg :=
  spectral_lower_of_valid X h0 c hc0 (valid_of_magic X c hc)

theorem card_Bas (N : ℕ) : ((Fintype.card (Bas N) : ℕ) : ℝ) = 2 ^ N := by simp [ZMod.card]

/-- tr M³ for any assignment is at most d(6|L| − 12 D₀) when deg ≥ D₀. -/
theorem trace_cube_le_of_deg (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (D₀ : ℕ)
    (hD : D₀ ≤ (configX X h0).deg) (s : V N → F) :
    (Mg X (gOf s) * Mg X (gOf s) * Mg X (gOf s)).trace.re ≤
      2 ^ N * (6 * (configX X h0).lines.card - 12 * D₀) := by
  rw [trace_cube_viol X h0 s]
  have hv : (D₀ : ℝ) ≤ ((configX X h0).violated s).card := by
    exact_mod_cast le_trans hD ((configX X h0).deg_le s)
  have e : ((2 : ℂ) ^ N * (6 * ((configX X h0).lines.card : ℂ) - 12 * ((configX X h0).violated s).card)).re
      = 2 ^ N * (6 * (configX X h0).lines.card - 12 * ((configX X h0).violated s).card) := by
    rw [show ((2 : ℂ) ^ N * (6 * ((configX X h0).lines.card : ℂ) - 12 * ((configX X h0).violated s).card))
        = (((2 : ℝ) ^ N * (6 * ((configX X h0).lines.card : ℝ) - 12 * ((configX X h0).violated s).card) : ℝ) : ℂ)
        by push_cast; ring, Complex.ofReal_re]
  rw [e]
  have : (0 : ℝ) < 2 ^ N := by positivity
  nlinarith

/-- **degree ⇒ magic.** -/
theorem magic_of_deg (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (D₀ : ℕ) (hD : D₀ ≤ (configX X h0).deg)
    (v : Bas N → ℂ) (hv : v ≠ 0) :
    ∃ E : ℝ, (∑ a ∈ X, |ev v a|) / ∑ i, Complex.normSq (v i) ≤ E ∧ E ^ 2 ≤ 2 ^ N * X.card ∧
      ∀ ν μ : ℝ, (∀ x : ℝ, (E + x) ^ 2 ≤ ((2 : ℝ) ^ N - 2) * (2 ^ N * X.card - E ^ 2 - x ^ 2) → μ ≤ x) →
        E ^ 3 + (2 * ν + μ) * (2 ^ N * X.card - E ^ 2) + (ν ^ 2 + 2 * ν * μ) * E +
          ((2 : ℝ) ^ N - 1) * (ν ^ 2 * μ) ≤ 2 ^ N * (6 * (configX X h0).lines.card - 12 * D₀) := by
  set M := Mg X (gOf (signOf v))
  have hnv : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  have hs : ((∑ a ∈ X, |ev v a|) / ∑ i, Complex.normSq (v i)) * (∑ i, Complex.normSq (v i)) ≤
      (star v ⬝ᵥ (M *ᵥ v)).re := by
    rw [div_mul_cancel₀ _ hnv.ne', quad_signOf]
  obtain ⟨E, hsE, hE2, hcub⟩ := sharp_cube_lower M (Mg_hermitian X _) v hv _ hs
  have htr : M.trace.re = 0 := by rw [trace_Mg X h0]; simp
  have htr2 : (M * M).trace.re = 2 ^ N * X.card := by
    rw [trace_Mg_sq X _ (gOf_pm _)]
    rw [show ((2 : ℂ) ^ N * (X.card : ℂ)) = (((2 : ℝ) ^ N * X.card : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [htr2] at hE2
  refine ⟨E, hsE, hE2, fun ν μ hμ => ?_⟩
  have h := hcub ν μ (fun x hx => hμ x (by rw [htr, htr2, card_Bas] at hx; nlinarith [hx]))
  rw [htr, htr2, card_Bas] at h
  have hup := trace_cube_le_of_deg X h0 D₀ hD (signOf v)
  linarith


/-! ### algebra for the two exact cases -/

theorem ell_W4 (r E x : ℝ) (hr : r ^ 2 = 6) (hr15 : 3 / 2 < r) (hE : 21 + 16 * r < E)
    (hx : 15 * x ^ 2 + 2 * E * x + 15 * E ^ 2 - 57120 ≤ 0) : 21 - 16 * r ≤ x := by
  by_contra h; push Not at h
  have ha : 0 < 21 - 16 * r - x := by linarith
  have hb : 0 < E - (21 + 16 * r) := by linarith
  have key : 15 * x ^ 2 + 2 * E * x + 15 * E ^ 2 - 57120 =
      15 * (21 - 16 * r - x) ^ 2 - 2 * (21 - 16 * r - x) * (E - (21 + 16 * r)) + 15 * (E - (21 + 16 * r)) ^ 2 +
      (448 * r - 672) * (21 - 16 * r - x) + (672 + 448 * r) * (E - (21 + 16 * r)) := by
    linear_combination 7168 * hr
  have h1 : 0 < (448 * r - 672) * (21 - 16 * r - x) := mul_pos (by linarith) ha
  have h2 : 0 < (672 + 448 * r) * (E - (21 + 16 * r)) := mul_pos (by linarith) hb
  have h3 : 0 ≤ 15 * (21 - 16 * r - x) ^ 2 - 2 * (21 - 16 * r - x) * (E - (21 + 16 * r)) +
      15 * (E - (21 + 16 * r)) ^ 2 := by
    nlinarith [sq_nonneg (21 - 16 * r - x - (E - (21 + 16 * r))), sq_nonneg (21 - 16 * r - x),
      sq_nonneg (E - (21 + 16 * r))]
  linarith

theorem cubic_W4 (r E : ℝ) (hr : r ^ 2 = 6) (hr0 : 0 < r) (hE : 21 + 16 * r < E) :
    211680 < E ^ 3 + (21 - 16 * r - 6) * (4080 - E ^ 2) + (9 - 6 * (21 - 16 * r)) * E + 135 * (21 - 16 * r) := by
  have hK : E ^ 3 + (21 - 16 * r - 6) * (4080 - E ^ 2) + (9 - 6 * (21 - 16 * r)) * E + 135 * (21 - 16 * r) - 211680 =
      (E - (21 + 16 * r)) * (E ^ 2 + 32 * E * r + 6 * E + 864 * r + 3081) := by
    linear_combination (512 * E + 13824) * hr
  have hb : 0 < E - (21 + 16 * r) := by linarith
  have hE0 : 0 < E := by linarith
  have hq : 0 < E ^ 2 + 32 * E * r + 6 * E + 864 * r + 3081 := by positivity
  nlinarith [mul_pos hb hq]

theorem ell_QP9 (r E x : ℝ) (hr : r ^ 2 = 2) (hr15 : 6 / 7 < r) (hE : 45 + 56 * r < E)
    (hx : 31 * x ^ 2 + 2 * E * x + 31 * E ^ 2 - 505920 ≤ 0) : 45 - 56 * r ≤ x := by
  by_contra h; push Not at h
  have ha : 0 < 45 - 56 * r - x := by linarith
  have hb : 0 < E - (45 + 56 * r) := by linarith
  have key : 31 * x ^ 2 + 2 * E * x + 31 * E ^ 2 - 505920 =
      31 * (45 - 56 * r - x) ^ 2 - 2 * (45 - 56 * r - x) * (E - (45 + 56 * r)) + 31 * (E - (45 + 56 * r)) ^ 2 +
      (3360 * r - 2880) * (45 - 56 * r - x) + (2880 + 3360 * r) * (E - (45 + 56 * r)) := by
    linear_combination 188160 * hr
  have h1 : 0 < (3360 * r - 2880) * (45 - 56 * r - x) := mul_pos (by linarith) ha
  have h2 : 0 < (2880 + 3360 * r) * (E - (45 + 56 * r)) := mul_pos (by linarith) hb
  have h3 : 0 ≤ 31 * (45 - 56 * r - x) ^ 2 - 2 * (45 - 56 * r - x) * (E - (45 + 56 * r)) +
      31 * (E - (45 + 56 * r)) ^ 2 := by
    nlinarith [sq_nonneg (45 - 56 * r - x - (E - (45 + 56 * r))), sq_nonneg (45 - 56 * r - x),
      sq_nonneg (E - (45 + 56 * r))]
  linarith

theorem cubic_QP9 (r E : ℝ) (hr : r ^ 2 = 2) (hr0 : 0 < r) (hE : 45 + 56 * r < E) :
    1874880 < E ^ 3 + (45 - 56 * r - 6) * (16864 - E ^ 2) + (9 - 6 * (45 - 56 * r)) * E + 279 * (45 - 56 * r) := by
  have hK : E ^ 3 + (45 - 56 * r - 6) * (16864 - E ^ 2) + (9 - 6 * (45 - 56 * r)) * E + 279 * (45 - 56 * r) -
      1874880 = (E - (45 + 56 * r)) * (E ^ 2 + 112 * E * r + 6 * E + 5712 * r + 12553) := by
    linear_combination (6272 * E + 319872) * hr
  have hb : 0 < E - (45 + 56 * r) := by linarith
  have hE0 : 0 < E := by linarith
  have hq : 0 < E ^ 2 + 112 * E * r + 6 * E + 5712 * r + 12553 := by positivity
  nlinarith [mul_pos hb hq]

/-! ### exact maximal magic on 4 qubits and on Q⁺(9,2) -/

/-- **Every 4-qubit state has Σ_{P ≠ I} |⟨P⟩| ≤ (21 + 16√6)‖v‖².** (deg W(7,2) = 1575 ⇒ magic bound.) -/
theorem stabnorm_W4_le (v : Bas 4 → ℂ) :
    ∑ a ∈ Wpts 4, |ev v a| ≤ (21 + 16 * Real.sqrt 6) * ∑ i, Complex.normSq (v i) := by
  by_cases hv : v = 0
  · subst hv; simp [ev]
  set r := Real.sqrt 6
  have hr : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr15 : 3 / 2 < r := by nlinarith
  have hnv : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  have hD : 1575 ≤ (configX (Wpts 4) (zero_not_mem_W 4)).deg := SectionSquare.W7_ge_1575
  obtain ⟨E, hsE, hE2, hcub⟩ := magic_of_deg (Wpts 4) (zero_not_mem_W 4) 1575 hD v hv
  have hcW : ((configX (Wpts 4) (zero_not_mem_W 4)).lines.card : ℝ) = 5355 := by
    exact_mod_cast lines_W4
  have hX : ((Wpts 4).card : ℝ) = 255 := by rw [card_Wpts]; norm_num
  rw [hcW, hX] at hcub; rw [hX] at hE2
  rw [← div_le_iff₀ hnv]
  by_contra hlt
  push Not at hlt
  have hEb : 21 + 16 * r < E := lt_of_lt_of_le hlt hsE
  have key := hcub (-3) (21 - 16 * r) (fun x hx => ell_W4 r E x hr hr15 hEb (by
    have h' := hx; ring_nf at h' ⊢; linarith))
  have := cubic_W4 r E hr hr0 hEb
  ring_nf at key this; linarith

/-- **Every 5-qubit state has Σ_{a∈Q⁺(9,2)} |⟨P_a⟩| ≤ (45 + 56√2)‖v‖².** (deg Q⁺(9,2) = 6975 ⇒ magic bound.) -/
theorem stabnorm_QP9_le (v : Bas 5 → ℂ) :
    ∑ a ∈ QP9, |ev v a| ≤ (45 + 56 * Real.sqrt 2) * ∑ i, Complex.normSq (v i) := by
  by_cases hv : v = 0
  · subst hv; simp [ev]
  set r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr15 : 6 / 7 < r := by nlinarith
  have hnv : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  have hD : 6975 ≤ (configX QP9 zero_not_mem_QP9).deg := by
    have := SectionSquare.QPs5_eq_6975; exact le_of_eq this.symm
  obtain ⟨E, hsE, hE2, hcub⟩ := magic_of_deg QP9 zero_not_mem_QP9 6975 hD v hv
  have hcW : ((configX QP9 zero_not_mem_QP9).lines.card : ℝ) = 23715 := by
    exact_mod_cast Qplus9_lines
  have hX : (QP9.card : ℝ) = 527 := by exact_mod_cast card_QP9
  rw [hcW, hX] at hcub; rw [hX] at hE2
  rw [← div_le_iff₀ hnv]
  by_contra hlt
  push Not at hlt
  have hEb : 45 + 56 * r < E := lt_of_lt_of_le hlt hsE
  have key := hcub (-3) (45 - 56 * r) (fun x hx => ell_QP9 r E x hr hr15 hEb (by
    have h' := hx; ring_nf at h' ⊢; linarith))
  have := cubic_QP9 r E hr hr0 hEb
  ring_nf at key this; linarith

end PauliCtx.Spectral
