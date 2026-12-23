/-
SectionCount.lean — exact counts for the elliptic quadric Q⁻(2N+1,2) on N+1 qubits:
  * `two_mul_card_Bs` : 2·#{w : q₊(w) = 1} = 4^N − 2^N
  * `card_OP_QMs`     : #ordered commuting pairs = |OP(W)| + 6 b(b−1),  b = #{q₊ = 1},
  * `lines_QMs`       : |L(Q⁻)| = |L(W)| + b(b−1).
-/
import PauliContextuality.SectionSquare
import PauliContextuality.SpectralW

open Matrix

namespace PauliCtx.SectionSquare

open Spectral

variable {N : ℕ}

/-- `V (N+1) ≃ F × F × V N` -/
def splitEquiv : F × F × V N ≃ V (N + 1) where
  toFun x := mk x.1 x.2.1 x.2.2
  invFun p := (p.1 0, p.2 0, tl p)
  left_inv x := by simp
  right_inv p := mk_eta p

theorem sum_V_succ {β : Type*} [AddCommMonoid β] (f : V (N + 1) → β) :
    ∑ p : V (N + 1), f p = ∑ x : F, ∑ z : F, ∑ w : V N, f (mk x z w) := by
  rw [← Fintype.sum_equiv splitEquiv (fun x => f (mk x.1 x.2.1 x.2.2)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

theorem card_Bs_int (N : ℕ) : ((Bs N).card : ℤ) = ∑ w : V N, if qplus w = 1 then 1 else 0 := by
  rw [Bs, Finset.card_filter]; push_cast; rfl

theorem two_mul_card_Bs (N : ℕ) : 2 * ((Bs N).card : ℤ) = 4 ^ N - 2 ^ N := by
  induction N with
  | zero => rw [card_Bs_int]; decide
  | succ N ih =>
    rw [card_Bs_int, sum_V_succ, sum_F, sum_F, sum_F]
    simp only [qplus_mk, zero_mul, mul_zero, zero_add, mul_one]
    have h1 : ∀ w : V N, (if 1 + qplus w = 1 then (1 : ℤ) else 0) = 1 - if qplus w = 1 then 1 else 0 := by
      intro w
      generalize qplus w = t
      revert t; decide
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_V]
    rw [← card_Bs_int]
    push_cast
    rw [pow_succ, pow_succ]
    linear_combination 2 * ih


/-! ### counting lines of Q⁻ -/

variable (N) in
/-- ordered commuting pairs of Q⁻ with first point in `A`, second in `B` -/
def opAB (A B : Finset (V (N + 1))) : Finset (V (N + 1) × V (N + 1)) :=
  (A ×ˢ B).filter (fun x => omega x.1 x.2 = 0 ∧ x.1 + x.2 ∈ QMs N)

theorem card_opAB (A B : Finset (V (N + 1))) :
    (opAB N A B).card = ∑ a ∈ A, ∑ b ∈ B, if omega a b = 0 ∧ a + b ∈ QMs N then 1 else 0 := by
  rw [opAB, Finset.card_filter, Finset.sum_product]

theorem HQs_sub {p : V (N + 1)} (hp : p ∈ HQs N) : p ∈ QMs N := (Finset.mem_filter.1 hp).1
theorem Os_sub {p : V (N + 1)} (hp : p ∈ Os N) : p ∈ QMs N := (Finset.mem_filter.1 hp).1

theorem mem_HQs_of {p : V (N + 1)} (hp : p ∈ QMs N) (h0 : p.1 0 = 0) : p ∈ HQs N :=
  Finset.mem_filter.2 ⟨hp, h0⟩
theorem mem_Os_of {p : V (N + 1)} (hp : p ∈ QMs N) (h0 : p.1 0 = 1) : p ∈ Os N :=
  Finset.mem_filter.2 ⟨hp, by rw [h0]; decide⟩

theorem card_OP_split :
    (OP (QMs N)).card = (opAB N (HQs N) (HQs N)).card + (opAB N (HQs N) (Os N)).card
      + (opAB N (Os N) (HQs N)).card + (opAB N (Os N) (Os N)).card := by
  rw [card_opAB, card_opAB, card_opAB, card_opAB]
  have : (OP (QMs N)).card = ∑ a ∈ QMs N, ∑ b ∈ QMs N,
      if omega a b = 0 ∧ a + b ∈ QMs N then 1 else 0 := by
    rw [OP, Finset.card_filter, Finset.sum_product]
  rw [this, ← Finset.sum_filter_add_sum_filter_not (QMs N) (fun p => p.1 0 = 0)]
  rw [← HQs, ← Os]
  simp_rw [← Finset.sum_filter_add_sum_filter_not (QMs N) (fun p => p.1 0 = 0) (fun b => ite _ _ _)]
  rw [← HQs, ← Os, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

theorem card_opHH : (opAB N (HQs N) (HQs N)).card = (OP (Wn N)).card := by
  symm
  refine Finset.card_nbij' (fun x => (hv x.1, hv x.2)) (fun x => (tl x.1, tl x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [OP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hu, hv'⟩, hω, huv⟩ := hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hv_mem.2 hu, hv_mem.2 hv'⟩, by rw [omega_hv]; exact hω, ?_⟩
    rw [hv_add hω]; exact HQs_sub (hv_mem.2 huv)
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨ha, hb⟩, hω, hab⟩ := hx
    have ea := HQs_eta ha; have eb := HQs_eta hb
    simp only [OP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    have hω' : omega (tl x.1) (tl x.2) = 0 := by rw [← omega_hv, ea.1, eb.1]; exact hω
    refine ⟨⟨ea.2, eb.2⟩, hω', ?_⟩
    rw [← hv_mem, ← hv_add hω', ea.1, eb.1]
    exact mem_HQs_of hab (by rw [fst0_add, HQs_fst ha, HQs_fst hb]; rfl)
  · intro x _; simp [hv]
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    simp [(HQs_eta hx.1.1).1, (HQs_eta hx.1.2).1]

theorem omega_add_self_left (a b : V (N + 1)) : omega (a + b) b = omega a b := by
  rw [omega_comm, omega_add_right, omega_self, add_zero, omega_comm]

theorem omega_add_self_right (a b : V (N + 1)) : omega a (a + b) = omega a b := by
  rw [omega_add_right, omega_self, zero_add]

theorem card_opHO : (opAB N (HQs N) (Os N)).card = (opAB N (Os N) (Os N)).card := by
  refine Finset.card_nbij' (fun x => (x.1 + x.2, x.2)) (fun x => (x.1 + x.2, x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨ha, hb⟩, hω, hab⟩ := hx
    refine ⟨⟨mem_Os_of hab (by rw [fst0_add, HQs_fst ha, Os_fst hb]; rfl), hb⟩,
      by rw [omega_add_self_left]; exact hω, ?_⟩
    rw [add_cancel_right']; exact HQs_sub ha
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨ha, hb⟩, hω, hab⟩ := hx
    refine ⟨⟨mem_HQs_of hab (by rw [fst0_add, Os_fst ha, Os_fst hb]; rfl), hb⟩,
      by rw [omega_add_self_left]; exact hω, ?_⟩
    rw [add_cancel_right']; exact Os_sub ha
  · intro x _; simp [add_cancel_right']
  · intro x _; simp [add_cancel_right']

theorem card_opOH : (opAB N (Os N) (HQs N)).card = (opAB N (Os N) (Os N)).card := by
  refine Finset.card_nbij' (fun x => (x.1, x.1 + x.2)) (fun x => (x.1, x.1 + x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨ha, hb⟩, hω, hab⟩ := hx
    refine ⟨⟨ha, mem_Os_of hab (by rw [fst0_add, Os_fst ha, HQs_fst hb]; rfl)⟩,
      by rw [omega_add_self_right]; exact hω, ?_⟩
    rw [add_cancel_left']; exact HQs_sub hb
  · intro x hx
    simp only [opAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
    obtain ⟨⟨ha, hb⟩, hω, hab⟩ := hx
    refine ⟨⟨ha, mem_HQs_of hab (by rw [fst0_add, Os_fst ha, Os_fst hb]; rfl)⟩,
      by rw [omega_add_self_right]; exact hω, ?_⟩
    rw [add_cancel_left']; exact Os_sub hb
  · intro x _; simp [add_cancel_left']
  · intro x _; simp [add_cancel_left']

theorem ind_OO {w w' : V N} (hw : w ∈ Bs N) (hw' : w' ∈ Bs N) (z z' : F) :
    (if omega (ov w z) (ov w' z') = 0 ∧ ov w z + ov w' z' ∈ QMs N then 1 else 0 : ℕ) =
      if z + z' = omega w w' ∧ w ≠ w' then 1 else 0 := by
  have hq : ov w z + ov w' z' ∈ QMs N ↔ ov w z + ov w' z' ∈ HQs N := by
    constructor
    · intro h; exact mem_HQs_of h (by rw [ov_add]; rfl)
    · exact HQs_sub
  have hne : w + w' ≠ 0 ↔ w ≠ w' := by
    constructor
    · intro h h'; apply h; rw [h']; exact add_self_V w'
    · intro h h'; apply h
      have := congrArg (· + w') h'; simpa [add_assoc, add_self_V] using this
  have e : (1 : F) * z' + z * 1 + omega w w' = 0 ↔ z + z' = omega w w' := by
    rw [one_mul, mul_one, F_add_eq_zero, add_comm]
  have hiff : (omega (ov w z) (ov w' z') = 0 ∧ ov w z + ov w' z' ∈ QMs N) ↔
      (z + z' = omega w w' ∧ w ≠ w') := by
    rw [hq, ov_add, mem_HQs_mk, qplus_add_B hw hw', ov, ov, omega_mk, hne, e]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
  by_cases h : z + z' = omega w w' ∧ w ≠ w'
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem card_opOO : (opAB N (Os N) (Os N)).card = 2 * ((Bs N).card * ((Bs N).card - 1)) := by
  rw [card_opAB, sum_Os]
  have : ∀ w ∈ Bs N, ∑ z : F, ∑ b ∈ Os N, (if omega (ov w z) b = 0 ∧ ov w z + b ∈ QMs N then 1 else 0)
      = 2 * ((Bs N).card - 1) := by
    intro w hw
    simp_rw [sum_Os]
    rw [Finset.sum_comm]
    have h2 : ∀ w' ∈ Bs N, ∑ z : F, ∑ z' : F,
        (if omega (ov w z) (ov w' z') = 0 ∧ ov w z + ov w' z' ∈ QMs N then 1 else 0 : ℕ) =
        if w ≠ w' then 2 else 0 := by
      intro w' hw'
      simp_rw [ind_OO hw hw']
      rw [sum_F, sum_F, sum_F]
      by_cases hne : w ≠ w'
      · simp only [hne, and_true, if_true, ne_eq, not_false_eq_true]
        generalize omega w w' = t; revert t; decide
      · simp only [hne, and_false, if_false, add_zero]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [show (Bs N).filter (fun w' => w ≠ w') = (Bs N).erase w by
      ext x; simp [Finset.mem_erase, eq_comm, and_comm]]
    rw [Finset.card_erase_of_mem hw]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  ring

theorem card_OP_QMs : (OP (QMs N)).card = (OP (Wn N)).card + 6 * ((Bs N).card * ((Bs N).card - 1)) := by
  rw [card_OP_split, card_opHH, card_opHO, card_opOH, card_opOO]
  ring

theorem lines_QMs (hN : 1 ≤ N) :
    12 * (configX (QMs N) zero_notin_QMs).lines.card
      = (4 ^ N - 1) * (4 ^ N - 4) + 12 * ((Bs N).card * ((Bs N).card - 1)) := by
  have h1 := six_mul_card (QMs N) zero_notin_QMs
  have h2 := card_OP_QMs (N := N)
  have h3 := card_OP_W N hN
  rw [show Wn N = Wpts N from rfl] at h2
  omega

theorem card_Wn (N : ℕ) : (Wn N).card = 4 ^ N - 1 := card_Wpts N

/-- the line count as an explicit integer, given `b = |B|` -/
theorem lines_QMs_eq (hN : 1 ≤ N) (L b : ℕ) (hb : 2 * b = 4 ^ N - 2 ^ N)
    (hL : 12 * L = (4 ^ N - 1) * (4 ^ N - 4) + 12 * (b * (b - 1))) :
    (configX (QMs N) zero_notin_QMs).lines.card = L ∧ (Bs N).card = b := by
  have hB := two_mul_card_Bs N
  have hb' : (Bs N).card = b := by
    have h4 : (2 : ℤ) ^ N ≤ 4 ^ N := by
      have : (2:ℤ) ^ N ≤ 2 ^ (2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
      rwa [pow_mul, show (2:ℤ)^2 = 4 by norm_num] at this
    have : (2 * b : ℤ) = 4 ^ N - 2 ^ N := by
      have h24 : 2 ^ N ≤ 4 ^ N := by exact_mod_cast h4
      rw [show (2 * b : ℤ) = ((2 * b : ℕ) : ℤ) by push_cast; ring, hb, Nat.cast_sub h24]; push_cast; ring
    omega
  refine ⟨?_, hb'⟩
  have := lines_QMs hN
  rw [hb'] at this
  omega

end PauliCtx.SectionSquare
