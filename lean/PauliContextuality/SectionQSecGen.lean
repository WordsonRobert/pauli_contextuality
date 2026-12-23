import PauliContextuality.SectionQSec

/-
# The symplectic-section bound for the hyperbolic quadric on every number of qubits

`QPs_sec_bound` needs three counts on `n = N + 1` qubits: the number of nonsingular points
(`q⁺ = 1`), the number of nonsingular sections through a line, and a transitivity count. Here they are
computed for every `n` by character sums over `F₂^{2n}`:

* `gauss0` : `∑ₓ (−1)^{q⁺(x)} = 2ⁿ`;
* `gaussG` : `∑ₓ (−1)^{q⁺(x) + ω(u,x)} = (−1)^{q⁺(u)} 2ⁿ` (shift `x ↦ x + u`);
* `orth0`  : `∑ₓ (−1)^{ω(u,x)} = 0` for `u ≠ 0`.

Consequences (with `P = 2ⁿ`): `2·#{q⁺ = 1} = P² − P`; every singular point is orthogonal to `(P² − 2P)/4`
nonsingular points; so every line lies in `(P² − 4P)/8` nonsingular sections; and for `q⁺(x) = 1`,
`ω(y₀, x) = 0`, `x ≠ y₀` there are `(P² − 4P)/8 > 0` (for `n ≥ 3`) nonsingular `y` with `ω(y₀,y) = ω(y,x) = 1`.

Main theorem (`QPs_sec_gen`), with `n = M + 3` qubits:

  `(32·4^M − 4·2^M) · deg W(M+2) ≤ (8·4^M − 4·2^M) · deg Q⁺(M+3)`,

i.e. `deg Q⁺(2n−1,2) ≥ (2ⁿ − 1)/(2ⁿ⁻² − 1) · deg W(2n−3,2)` for every `n ≥ 3`.
-/

namespace PauliCtx.SectionSquare

open Spectral Config

variable {N : ℕ}

theorem qplus_zero_gen : qplus (0 : V N) = 0 := by simp [qplus]

theorem ne_zero_of_qplus {x : V N} (hx : qplus x = 1) : x ≠ 0 := by
  rintro rfl; rw [qplus_zero_gen] at hx; exact absurd hx (by decide)

/-- Gauss sum of the hyperbolic form. -/
theorem gauss0 (N : ℕ) : ∑ x : V N, pm (qplus x) = 2 ^ N := by
  induction N with
  | zero =>
    have h : ∀ x : V 0, qplus x = 0 := fun x => by simp [qplus]
    simp only [h, Finset.sum_const, Finset.card_univ, card_V]
    simp [pm]
  | succ N ih =>
    rw [sum_V_succ, sum_F, sum_F, sum_F]
    simp only [qplus_mk, pm_add, ← Finset.mul_sum, ih]
    simp [pm, pow_succ]
    ring

/-- Shifted Gauss sum. -/
theorem gaussG (u : V N) : ∑ x : V N, pm (qplus x + omega u x) = pm (qplus u) * 2 ^ N := by
  rw [← Equiv.sum_comp (Equiv.addRight u)]
  have h : ∀ x : V N, qplus ((Equiv.addRight u) x) + omega u ((Equiv.addRight u) x) =
      qplus x + qplus u := by
    intro x
    simp only [Equiv.coe_addRight, qplus_add, omega_add_right, omega_self, omega_comm u x]
    generalize qplus x = a; generalize qplus u = b; generalize omega x u = c
    revert a b c; decide
  simp only [h, pm_add, ← Finset.sum_mul, gauss0]
  ring

/-- Orthogonality of characters. -/
theorem orth0 {u : V N} (hu : u ≠ 0) : ∑ x : V N, pm (omega u x) = 0 := by
  obtain ⟨c, hc⟩ := exists_omega_one hu
  have h := Equiv.sum_comp (Equiv.addRight c) (fun x => pm (omega u x))
  simp only [Equiv.coe_addRight, omega_add_right, hc, pm_add, ← Finset.sum_mul] at h
  have h1 : pm 1 = -1 := rfl
  rw [h1] at h
  linarith

theorem sum_one_V : ∑ _x : V N, (1 : ℤ) = 4 ^ N := by
  simp [Finset.card_univ]; rw [← mul_pow]; norm_num

/-! ### counting through characters -/

theorem two_card_one {α : Type*} (S : Finset α) (f : α → F) :
    2 * ((S.filter (fun x => f x = 1)).card : ℤ) = ∑ x ∈ S, (1 - pm (f x)) := by
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = a; revert a; decide

theorem four_card_10 {α : Type*} (S : Finset α) (f g : α → F) :
    4 * ((S.filter (fun x => f x = 1 ∧ g x = 0)).card : ℤ) =
      ∑ x ∈ S, (1 - pm (f x) + pm (g x) - pm (f x + g x)) := by
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = a; generalize g x = b; revert a b; decide

theorem eight_card_111 {α : Type*} (S : Finset α) (f g h : α → F) :
    8 * ((S.filter (fun x => f x = 1 ∧ g x = 1 ∧ h x = 1)).card : ℤ) =
      ∑ x ∈ S, (1 - pm (f x) - pm (g x) - pm (h x) + pm (f x + g x) + pm (f x + h x) +
        pm (g x + h x) - pm (f x + g x + h x)) := by
  rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = a; generalize g x = b; generalize h x = c; revert a b c; decide

/-- `2·#{q⁺ = 1} = 4ⁿ − 2ⁿ`. -/
theorem two_card_ns (N : ℕ) :
    2 * ((Finset.univ.filter (fun x : V N => qplus x = 1)).card : ℤ) = 4 ^ N - 2 ^ N := by
  rw [two_card_one, Finset.sum_sub_distrib, sum_one_V, gauss0]

/-- A singular point is orthogonal to `(4ⁿ − 2·2ⁿ)/4` nonsingular points. -/
theorem four_card_ptcov {v : V N} (hv : v ∈ QPs N) :
    4 * ((Finset.univ.filter (fun x : V N => qplus x = 1 ∧ omega v x = 0)).card : ℤ) =
      4 ^ N - 2 * 2 ^ N := by
  simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rw [four_card_10, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_one_V, gauss0, orth0 hv.1, gaussG, hv.2]
  have : pm 0 = 1 := rfl
  rw [this]; ring

/-- The transitivity count: `8·#{y : q⁺(y) = 1, ω(a,y) = 1, ω(y,x) = 1} = 4ⁿ − 4·2ⁿ`
when `q⁺(a) = q⁺(x) = 1`, `ω(a,x) = 0`, `a ≠ x`. -/
theorem eight_card_trans {a x : V N} (ha : qplus a = 1) (hx : qplus x = 1) (hax : omega a x = 0)
    (hne : a ≠ x) :
    8 * ((Finset.univ.filter (fun y : V N => qplus y = 1 ∧ omega a y = 1 ∧ omega y x = 1)).card : ℤ) =
      4 ^ N - 4 * 2 ^ N := by
  rw [eight_card_111]
  have hs : ∀ y : V N, (1 - pm (qplus y) - pm (omega a y) - pm (omega y x) + pm (qplus y + omega a y) +
      pm (qplus y + omega y x) + pm (omega a y + omega y x) - pm (qplus y + omega a y + omega y x)) =
      (1 - pm (qplus y) - pm (omega a y) - pm (omega x y) + pm (qplus y + omega a y) +
      pm (qplus y + omega x y) + pm (omega (a + x) y) - pm (qplus y + omega (a + x) y)) := by
    intro y
    simp only [omega_comm y x, omega_add_left, add_assoc]
  rw [Finset.sum_congr rfl (fun y _ => hs y)]
  have hax' : a + x ≠ 0 := fun h => hne (by
    have := congrArg (· + x) h; simpa [add_assoc, add_self_V] using this)
  have hq : qplus (a + x) = 0 := by rw [qplus_add, ha, hx, hax]; decide
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_one_V, gauss0, orth0 (ne_zero_of_qplus ha), orth0 (ne_zero_of_qplus hx), gaussG, gaussG,
    orth0 hax', gaussG, ha, hx, hq]
  have h0 : pm 0 = 1 := rfl
  have h1 : pm 1 = -1 := rfl
  rw [h0, h1]; ring

theorem two_pow_ge (M : ℕ) : 1 ≤ 2 ^ M := Nat.one_le_two_pow

/-- Transitivity of nonsingular points by at most two reflections, on every `n ≥ 3`. -/
theorem trans_gen (M : ℕ) : ∀ x : V (M + 2 + 1), qplus x = 1 →
    x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1 := by
  intro x hx
  by_cases h1 : x = y0
  · exact Or.inl h1
  by_cases h2 : omega y0 x = 1
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have h2' : omega y0 x = 0 := by
    generalize omega y0 x = t at h2; revert t; decide
  have key := eight_card_trans qplus_y0 hx h2' (Ne.symm h1)
  have hpos : (0 : ℤ) < 4 ^ (M + 2 + 1) - 4 * 2 ^ (M + 2 + 1) := by
    have e : (4 : ℤ) ^ (M + 2 + 1) = 2 ^ (M + 2 + 1) * 2 ^ (M + 2 + 1) := by
      rw [← mul_pow]; norm_num
    have hk : (8 : ℤ) ≤ 2 ^ (M + 2 + 1) := by
      have : (2 : ℤ) ^ (M + 2 + 1) = 2 ^ M * 8 := by ring
      rw [this]; have := (two_pow_ge M); have : (1 : ℤ) ≤ 2 ^ M := by exact_mod_cast this
      linarith
    rw [e]; nlinarith
  have hne : (Finset.univ.filter (fun y : V (M + 2 + 1) =>
      qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1)).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℤ) < ((Finset.univ.filter (fun y : V (M + 2 + 1) =>
      qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1)).card : ℤ) := by linarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ := hne
  exact ⟨y, (Finset.mem_filter.1 hy).2⟩

/-- **Section bound on every number of qubits.** With `n = M + 3` qubits:
`(32·4^M − 4·2^M) · deg W(M+2) ≤ (8·4^M − 4·2^M) · deg Q⁺(M+3)`, that is
`deg Q⁺(2n−1,2) ≥ (2ⁿ−1)/(2ⁿ⁻²−1) · deg W(2n−3,2)`. -/
theorem QPs_sec_gen (M : ℕ) :
    (32 * 4 ^ M - 4 * 2 ^ M) * (W (M + 2)).deg ≤
      (8 * 4 ^ M - 4 * 2 ^ M) * (configX (QPs (M + 2 + 1)) (zero_notin_QPs _)).deg := by
  set k := 2 ^ M with hkdef
  have h4 : 4 ^ M = k * k := by rw [hkdef, ← mul_pow]; norm_num
  have hk : 1 ≤ k := two_pow_ge M
  have hP : (2 : ℤ) ^ (M + 2 + 1) = 8 * k := by
    rw [pow_add, hkdef]; push_cast; ring
  have hQ : (4 : ℤ) ^ (M + 2 + 1) = 64 * (k * k) := by
    have h4' : (4 : ℤ) ^ M = (k : ℤ) * k := by exact_mod_cast h4
    rw [pow_add, pow_add, h4']; ring
  -- the three counts
  have hT := two_card_ns (M + 2 + 1)
  rw [hQ, hP] at hT
  have hTn : (Finset.univ.filter (fun x : V (M + 2 + 1) => qplus x = 1)).card = 32 * (k * k) - 4 * k := by
    have hkk : k ≤ k * k := Nat.le_mul_self k
    zify [show 4 * k ≤ 32 * (k * k) by nlinarith]
    linarith
  have hE : ∀ v ∈ QPs (M + 2 + 1), (Finset.univ.filter
      (fun x : V (M + 2 + 1) => qplus x = 1 ∧ omega v x = 0)).card = 16 * (k * k) - 4 * k := by
    intro v hv
    have h := four_card_ptcov hv
    rw [hQ, hP] at h
    zify [show 4 * k ≤ 16 * (k * k) by nlinarith]
    linarith
  have hc : 2 * (8 * (k * k) - 4 * k) + (32 * (k * k) - 4 * k) = 3 * (16 * (k * k) - 4 * k) := by
    have : 4 * k ≤ 8 * (k * k) := by nlinarith
    zify [this, show 4 * k ≤ 32 * (k * k) by nlinarith, show 4 * k ≤ 16 * (k * k) by nlinarith]
    ring
  have hcpos : 0 < 8 * (k * k) - 4 * k := by
    have : 4 * k < 8 * (k * k) := by nlinarith
    omega
  have h := QPs_sec_bound (N := M + 2) _ hcpos
    (cov_of _ _ (cov_of_pt _ _ _ _ hTn hE hc)) (trans_gen M)
  rw [Fintype.card_subtype, hTn] at h
  rw [h4]
  have e1 : 32 * (k * k) - 4 * k = 32 * (k * k) - 4 * k := rfl
  exact h

/-! ### instances and the exactness question

Equality in `QPs_sec_gen` would need every nonsingular section of an optimal Q⁺ assignment to be an optimal W
assignment, and `(2ⁿ−1)/(2ⁿ⁻²−1) · deg W(2n−3,2)` to be an integer. At `n = 6` the ratio is `21/5`, at `n = 7` it is
`127/31`. The best known values deg W(9,2) ≤ 31479 and deg W(11,2) ≤ 553140 are not divisible by 5 and 31, so if
they are the true values the bound is not attained there; it then still gives the lower bounds below. -/

/-- The 6-qubit instance from the general theorem: `2016 · deg W(9,2) ≤ 480 · deg Q⁺(11,2)`. -/
theorem QPs6_sec' : 2016 * (W 5).deg ≤ 480 * (configX (QPs 6) (zero_notin_QPs _)).deg := by
  have h := QPs_sec_gen 3
  rw [degQP_congr (show 3 + 2 + 1 = 6 from rfl)] at h
  have e : (W (3 + 2)).deg = (W 5).deg := rfl
  rw [e] at h
  norm_num at h
  exact h

/-- The 7-qubit instance: `8128 · deg W(11,2) ≤ 1984 · deg Q⁺(13,2)`. -/
theorem QPs7_sec : 8128 * (W 6).deg ≤ 1984 * (configX (QPs 7) (zero_notin_QPs _)).deg := by
  have h := QPs_sec_gen 4
  rw [degQP_congr (show 4 + 2 + 1 = 7 from rfl)] at h
  have e : (W (4 + 2)).deg = (W 6).deg := rfl
  rw [e] at h
  norm_num at h
  exact h

/-- If deg W(9,2) = 31479 (best known), then deg Q⁺(11,2) ≥ 132212; the upper bound is 132391 (`QPs6_le_wit`). -/
theorem QPs6_ge_of_W9 (hw : 31479 ≤ (W 5).deg) : 132212 ≤ (configX (QPs 6) (zero_notin_QPs _)).deg := by
  have h := QPs6_sec'
  generalize (configX (QPs 6) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 5).deg = w at h hw
  omega

/-- Equality in the 6-qubit section bound forces `5 ∣ deg W(9,2)`. -/
theorem QPs6_exact_dvd (h : 2016 * (W 5).deg = 480 * (configX (QPs 6) (zero_notin_QPs _)).deg) :
    5 ∣ (W 5).deg := by
  generalize (configX (QPs 6) (zero_notin_QPs _)).deg = d at h
  generalize (W 5).deg = w at h ⊢
  omega

/-- If deg W(11,2) = 553140 (best known), then deg Q⁺(13,2) ≥ 2266090. -/
theorem QPs7_ge_of_W11 (hw : 553140 ≤ (W 6).deg) : 2266090 ≤ (configX (QPs 7) (zero_notin_QPs _)).deg := by
  have h := QPs7_sec
  generalize (configX (QPs 7) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 6).deg = w at h hw
  omega

/-- Equality in the 7-qubit section bound forces `31 ∣ deg W(11,2)`. -/
theorem QPs7_exact_dvd (h : 8128 * (W 6).deg = 1984 * (configX (QPs 7) (zero_notin_QPs _)).deg) :
    31 ∣ (W 6).deg := by
  generalize (configX (QPs 7) (zero_notin_QPs _)).deg = d at h
  generalize (W 6).deg = w at h ⊢
  omega

end PauliCtx.SectionSquare
