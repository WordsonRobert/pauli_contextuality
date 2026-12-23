/-
GadgetSep.lean — item 6 (R34): the structure lemma for the log-qubit reduction, finite part.
For one Peres–Mermin gadget and every set U of its 18 lines (all 2^18 of them, checked with plain bit
arithmetic and native_decide, then transferred to the Finset statements by proved bridge lemmas):
  * `gad_aux_two`      : a proper nonempty U leaves at least two auxiliary points uncancelled;
  * `gad_weight_three` : with any flips of the three target blocks, total weight ≤ 3 forces U to be a single line
                         (no flips) or the complement of one (all flips).
-/
import PauliContextuality.GadgetSepCheck

namespace PauliCtx.Hardness

open Finset

/-! ### the Finset quantities -/

def auxS (U : Finset (Fin 18)) (k : Fin 21) : F :=
  ∑ j ∈ U, if (∃ i, gvar j i = Sum.inr k) then 1 else 0

def tgtS (U : Finset (Fin 18)) (i : Fin 3) (r : Fin 4) : F :=
  ∑ j ∈ U, if (∃ i', gvar j i' = Sum.inl (i, r)) then 1 else 0

def auxW (U : Finset (Fin 18)) : ℕ := (univ.filter (fun k => auxS U k ≠ 0)).card

def tgtW (U : Finset (Fin 18)) (f : Fin 3 → F) : ℕ :=
  ∑ i, (univ.filter (fun r => tgtS U i r + f i ≠ 0)).card

/-! ### bridge lemmas -/

theorem nat_all_of : ∀ (n : ℕ) (f : (i : ℕ) → i < n → Bool), Nat.all n f = true → ∀ i (hi : i < n), f i hi = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, f, h, i, hi => by
    simp only [Nat.all, Bool.and_eq_true] at h
    by_cases hin : i < n
    · exact nat_all_of n _ h.1 i hin
    · obtain rfl : i = n := by omega
      exact h.2

theorem countP_range_eq (n : ℕ) (P : ℕ → Bool) :
    (List.range n).countP P = ∑ i ∈ Finset.range n, if P i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]; simp [List.countP_cons]

theorem card_filter_fin (n : ℕ) (P : ℕ → Bool) :
    (univ.filter (fun j : Fin n => P j.val = true)).card = (List.range n).countP P := by
  rw [countP_range_eq, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if P i = true then 1 else 0)]

theorem mask_exists (U : Finset (Fin 18)) : ∃ m < 2 ^ 18, ∀ j : Fin 18, j ∈ U ↔ m.testBit j.val = true := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by norm_num, fun j => by simp⟩
  | insert a U _ ih =>
    obtain ⟨m, hm, hU⟩ := ih
    refine ⟨m ||| 2 ^ a.val, Nat.or_lt_two_pow hm (Nat.pow_lt_pow_right (by norm_num) a.isLt), fun j => ?_⟩
    rw [Finset.mem_insert, hU, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    tauto

theorem natCast_F_ne_zero (n : ℕ) : ((n : F) ≠ 0) ↔ (n % 2 == 1) = true := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; simp only [beq_iff_eq]; omega

section bridge

variable (U : Finset (Fin 18)) (m : ℕ) (hU : ∀ j : Fin 18, j ∈ U ↔ m.testBit j.val = true)
include hU

theorem auxS_eq (k : Fin 21) : auxS U k = (cntA m k.val : F) := by
  unfold auxS cntA
  rw [Finset.sum_boole, ← card_filter_fin 18]
  congr 2
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hU, ← auxIn'_iff, auxIn']

theorem tgtS_eq (i : Fin 3) (r : Fin 4) : tgtS U i r = (cntT m (4 * i.val + r.val) : F) := by
  unfold tgtS cntT
  rw [Finset.sum_boole, ← card_filter_fin 18]
  congr 2
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, hU, ← tgtIn'_iff, tgtIn']

theorem auxW_eq : auxW U = fAuxW m := by
  unfold auxW fAuxW
  rw [← card_filter_fin 21]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, auxS_eq U m hU, natCast_F_ne_zero]

theorem tgtW_eq (f : Fin 3 → F) (fb : ℕ) (hf : ∀ i : Fin 3, f i = if fb.testBit i.val then 1 else 0) :
    tgtW U f = fTgtW m fb := by
  have h1 : ∀ i : Fin 3, (univ.filter (fun r => tgtS U i r + f i ≠ 0)).card = fTgt m fb i.val := by
    intro i
    unfold fTgt
    rw [← card_filter_fin 4]
    congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tgtS_eq U m hU, hf]
    by_cases hb : fb.testBit i.val = true
    · simp only [hb, if_true, bne_iff_ne, ne_eq]
      rcases Nat.mod_two_eq_zero_or_one (cntT m (4 * i.val + r.val)) with h | h
      · have : ((cntT m (4 * i.val + r.val) : ℕ) : F) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; omega
        simp [this, h]
      · have : ((cntT m (4 * i.val + r.val) : ℕ) : F) = 1 := by
          rw [← ZMod.natCast_mod, h]; simp
        rw [this, h]; decide
    · simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, if_false, add_zero, natCast_F_ne_zero, Bool.bne_false]
  unfold tgtW fTgtW
  rw [Fin.sum_univ_three, h1, h1, h1]; rfl

end bridge

theorem f_code : ∀ f : Fin 3 → F, ∃ fb < 8, ∀ i : Fin 3, f i = if fb.testBit i.val then 1 else 0 := by decide

/-! ### the finite gadget facts -/

/-- a proper nonempty set of gadget lines leaves at least two auxiliary points uncancelled -/
theorem gad_aux_two (U : Finset (Fin 18)) (h1 : U ≠ ∅) (h2 : U ≠ univ) : 2 ≤ auxW U := by
  obtain ⟨m, hm, hU⟩ := mask_exists U
  have hc := nat_all_of _ _ chk1_all m hm
  rw [auxW_eq U m hU]
  unfold chk1 at hc
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with (h | h) | h
  · exfalso; apply h1; ext j; simp [hU, h]
  · exfalso; apply h2; ext j; simp only [hU, h, Finset.mem_univ, iff_true, Nat.testBit_two_pow_sub_one]
    simp [j.isLt]
  · exact h

/-- with any flips of the three target blocks, total weight ≤ 3 forces a single line or its complement -/
theorem gad_weight_three (U : Finset (Fin 18)) (f : Fin 3 → F) (h1 : U ≠ ∅) (h2 : U ≠ univ)
    (hw : auxW U + tgtW U f ≤ 3) :
    ∃ j, (U = {j} ∧ f = 0) ∨ (U = univ.erase j ∧ f = fun _ => 1) := by
  obtain ⟨m, hm, hU⟩ := mask_exists U
  obtain ⟨fb, hfb, hf⟩ := f_code f
  have hc := nat_all_of _ _ (nat_all_of _ _ chk2_all m hm) fb hfb
  rw [auxW_eq U m hU, tgtW_eq U m hU f fb hf] at hw
  unfold chk2 at hc
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true] at hc
  rcases hc with ((h | h) | h) | ⟨j, hj, h⟩
  · exfalso; apply h1; ext j; simp [hU, h]
  · exfalso; apply h2; ext j; simp only [hU, h, Finset.mem_univ, iff_true, Nat.testBit_two_pow_sub_one]
    simp [j.isLt]
  · omega
  · refine ⟨⟨j, hj⟩, ?_⟩
    rcases h with ⟨hm1, hf1⟩ | ⟨hm1, hf1⟩
    · left; constructor
      · ext i; rw [hU, hm1, Nat.testBit_two_pow]; simp [Fin.ext_iff, eq_comm]
      · funext i; rw [hf, hf1]; simp
    · right; constructor
      · ext i; rw [hU, hm1, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, i.isLt, decide_true, Bool.true_xor,
          Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
        exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
      · funext i; rw [hf, hf1]; fin_cases i <;> rfl

theorem auxS_univ : ∀ k, auxS univ k = 0 := by decide
theorem tgtS_univ : ∀ i r, tgtS univ i r = 1 := by decide
theorem auxS_empty (k : Fin 21) : auxS ∅ k = 0 := by simp [auxS]
theorem tgtS_empty (i : Fin 3) (r : Fin 4) : tgtS ∅ i r = 0 := by simp [tgtS]

end PauliCtx.Hardness
