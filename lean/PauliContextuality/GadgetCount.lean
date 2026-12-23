/-
GadgetCount.lean — item 6 (R34): O(log n) random homogeneous Z-parts separate every non-line.

  * `count_sep` (abstract): if every w in a finite set W pairs nontrivially with some vector of a subspace S₀ of
    F^ι, then m ≥ log₂(|W| + 1) vectors of S₀ can be chosen so that every w ∈ W pairs nontrivially with one of them
    (counting: the bad tuples for w are exactly a 2^{−m} fraction).
  * `exists_zeta`: for the gadget system of an E3 system there is ζ : GV → F^m, m any number with
    (|GV| + 1)^3 < 2^m, that sums to zero on every gadget line and on no other set of 1, 2 or 3 points.
-/
import PauliContextuality.GadgetStruct

set_option linter.unusedSectionVars false

namespace PauliCtx.Hardness

open Finset Classical

/-! ### abstract counting -/

theorem F_eq_one_of_neG : ∀ x : F, x ≠ 0 → x = 1 := by decide
theorem F_one_add_one : (1 : F) + 1 = 0 := by decide

section count

variable {ι : Type} [Fintype ι]

theorem sub_add_self (S₀ : Submodule F (ι → F)) (k r₀ : S₀) : k + r₀ + r₀ = k := by
  rw [add_assoc]
  have : r₀ + r₀ = 0 := by
    ext i; simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply]; exact add_self_F _
  rw [this, add_zero]

/-- splitting a subspace along a functional that takes the value 1 -/
noncomputable def splitEquivG (S₀ : Submodule F (ι → F)) (w : ι → F) (r₀ : S₀) (h₀ : w ⬝ᵥ r₀.1 = 1) :
    S₀ ≃ {r : S₀ // w ⬝ᵥ r.1 = 0} ⊕ {r : S₀ // w ⬝ᵥ r.1 = 0} where
  toFun r := if h : w ⬝ᵥ r.1 = 0 then Sum.inl ⟨r, h⟩ else Sum.inr ⟨r + r₀, by
    have : w ⬝ᵥ r.1 = 1 := F_eq_one_of_neG _ h
    simp only [Submodule.coe_add, dotProduct_add, this, h₀]; exact F_one_add_one⟩
  invFun s := match s with
    | Sum.inl k => k.1
    | Sum.inr k => k.1 + r₀
  left_inv r := by
    by_cases h : w ⬝ᵥ r.1 = 0
    · simp [h]
    · simp only [h, dite_false]
      exact sub_add_self S₀ r r₀
  right_inv s := by
    rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
    · simp [hk]
    · have h1 : ¬ w ⬝ᵥ (k + r₀).1 = 0 := by
        simp only [Submodule.coe_add, dotProduct_add, hk, h₀, zero_add]; exact one_ne_zero
      simp only [h1, dite_false]
      congr 1; apply Subtype.ext
      show k + r₀ + r₀ = k
      exact sub_add_self S₀ k r₀

theorem count_sep (S₀ : Submodule F (ι → F)) (W : Finset (ι → F)) (hW : ∀ w ∈ W, ∃ r ∈ S₀, w ⬝ᵥ r ≠ 0)
    (m : ℕ) (hm : W.card < 2 ^ m) :
    ∃ ρ : Fin m → (ι → F), (∀ k, ρ k ∈ S₀) ∧ ∀ w ∈ W, ∃ k, w ⬝ᵥ ρ k ≠ 0 := by
  -- every w splits S₀ in half
  have hhalf : ∀ w ∈ W, Fintype.card S₀ = 2 * Fintype.card {r : S₀ // w ⬝ᵥ r.1 = 0} := by
    intro w hw
    obtain ⟨r, hr, hne⟩ := hW w hw
    have h1 : w ⬝ᵥ r = 1 := F_eq_one_of_neG _ hne
    rw [Fintype.card_congr (splitEquivG S₀ w ⟨r, hr⟩ h1), Fintype.card_sum]; ring
  -- the bad tuples of w
  have hbad : ∀ w ∈ W, (univ.filter (fun ρ : Fin m → S₀ => ∀ k, w ⬝ᵥ (ρ k).1 = 0)).card * 2 ^ m =
      Fintype.card (Fin m → S₀) := by
    intro w hw
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (r : S₀) => w ⬝ᵥ r.1 = 0)),
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hhalf w hw, mul_pow, mul_comm]
  by_contra hno
  push Not at hno
  have hall : (univ : Finset (Fin m → S₀)) ⊆
      W.biUnion (fun w => univ.filter (fun ρ : Fin m → S₀ => ∀ k, w ⬝ᵥ (ρ k).1 = 0)) := by
    intro ρ _
    obtain ⟨w, hw, hk⟩ := hno (fun k => (ρ k).1) (fun k => (ρ k).2)
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  have hc := (Finset.card_le_card hall).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at hc
  have hc2 : Fintype.card (Fin m → S₀) * 2 ^ m ≤ W.card * Fintype.card (Fin m → S₀) := by
    calc Fintype.card (Fin m → S₀) * 2 ^ m
        ≤ (∑ w ∈ W, (univ.filter (fun ρ : Fin m → S₀ => ∀ k, w ⬝ᵥ (ρ k).1 = 0)).card) * 2 ^ m :=
          Nat.mul_le_mul_right _ hc
      _ = ∑ w ∈ W, Fintype.card (Fin m → S₀) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl hbad
      _ = W.card * Fintype.card (Fin m → S₀) := by rw [Finset.sum_const, smul_eq_mul]
  have hpos : 0 < Fintype.card (Fin m → S₀) := Fintype.card_pos
  have : 2 ^ m ≤ W.card := by
    rw [mul_comm] at hc2; exact Nat.le_of_mul_le_mul_right hc2 hpos
  omega

end count

/-! ### application to the gadget system -/

variable {ν ε : Type} [Fintype ν] [DecidableEq ν] [Fintype ε] [DecidableEq ε] (S : E3 ν ε)

/-- indicator vector of a set of points -/
noncomputable def indV (A : Finset (GV ν ε)) : GV ν ε → F := fun p => if p ∈ A then 1 else 0

theorem suppV_indV (A : Finset (GV ν ε)) : suppV (indV A) = A := by
  ext p; simp [suppV, indV]

/-- the homogeneous solutions: vectors orthogonal to every gadget line -/
noncomputable def homSol : Submodule F (GV ν ε → F) where
  carrier := {r | ∀ q, lineVec S q ⬝ᵥ r = 0}
  add_mem' ha hb q := by rw [dotProduct_add, ha q, hb q, add_zero]
  zero_mem' q := dotProduct_zero _
  smul_mem' c r hr q := by rw [dotProduct_smul, hr q, smul_zero]

theorem mem_span_lineVec {w : GV ν ε → F} (hw : w ∈ Submodule.span F (Set.range (lineVec S))) :
    ∃ T, w = wT S T := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  refine ⟨univ.filter (fun q => c q ≠ 0), ?_⟩
  unfold wT
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : c q = 0
  · simp [h]
  · have : c q = 1 := F_eq_one_of_neG _ h
    simp [this]

/-- **non-lines are not in the line span** -/
theorem indV_not_mem (A : Finset (GV ν ε)) (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3) (hA : A ∉ (PsiG S).lines) :
    indV A ∉ Submodule.span F (Set.range (lineVec S)) := by
  intro hmem
  obtain ⟨T, hT⟩ := mem_span_lineVec S hmem
  have hne : wT S T ≠ 0 := by
    rw [← hT]; intro h0
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
    have := congrFun h0 p; simp [indV, hp] at this
  have hw : (suppV (wT S T)).card ≤ 3 := by rw [← hT, suppV_indV]; exact h3
  obtain ⟨q, hq⟩ := wT_structure S T hne hw
  apply hA
  have : A = gset S q := by
    rw [← suppV_indV A, hT, hq]; ext p; simp [suppV, lineVec]
  rw [this, PsiG_lines]; exact Finset.mem_image_of_mem _ (Finset.mem_univ q)

theorem exists_homSol_pair (A : Finset (GV ν ε)) (h1 : 1 ≤ A.card) (h3 : A.card ≤ 3) (hA : A ∉ (PsiG S).lines) :
    ∃ r ∈ homSol S, indV A ⬝ᵥ r ≠ 0 := by
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (indV_not_mem S A h1 h3 hA) inferInstance
  let r : GV ν ε → F := fun p => φ (fun j => if p = j then 1 else 0)
  have hpair : ∀ u : GV ν ε → F, u ⬝ᵥ r = φ u := by
    intro u; rw [LinearMap.pi_apply_eq_sum_univ φ u]; simp [dotProduct, r]
  refine ⟨r, fun q => ?_, by rw [hpair]; exact hφ⟩
  rw [hpair]
  have : φ (lineVec S q) ∈ (Submodule.span F (Set.range (lineVec S))).map φ :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, rfl⟩)
  rw [hmap] at this; exact (Submodule.mem_bot F).1 this

/-- the bad sets: 1–3 points that do not form a gadget line -/
noncomputable def badSets : Finset (Finset (GV ν ε)) :=
  univ.filter (fun A => 1 ≤ A.card ∧ A.card ≤ 3 ∧ A ∉ (PsiG S).lines)

theorem card_badSets : (badSets S).card ≤ (Fintype.card (GV ν ε) + 1) ^ 3 := by
  set n := Fintype.card (GV ν ε)
  have hsub : badSets S ⊆ (powersetCard 1 univ ∪ powersetCard 2 univ) ∪ powersetCard 3 univ := by
    intro A hA
    obtain ⟨h1, h3, -⟩ := (Finset.mem_filter.1 hA).2
    have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have hu := Finset.card_union_le (powersetCard 1 (univ : Finset (GV ν ε))) (powersetCard 2 univ)
  simp only [Finset.card_powersetCard, Finset.card_univ] at hu ⊢
  have a1 := Nat.choose_le_pow n 1
  have a2 := Nat.choose_le_pow n 2
  have a3 := Nat.choose_le_pow n 3
  nlinarith

/-- **Separating Z-parts.** -/
theorem exists_zeta (m : ℕ) (hm : (Fintype.card (GV ν ε) + 1) ^ 3 < 2 ^ m) :
    ∃ ζ : GV ν ε → Fin m → F, (∀ q, ∑ p ∈ gset S q, ζ p = 0) ∧
      ∀ A : Finset (GV ν ε), 1 ≤ A.card → A.card ≤ 3 → ∑ p ∈ A, ζ p = 0 → A ∈ (PsiG S).lines := by
  have hW : ∀ w ∈ (badSets S).image indV, ∃ r ∈ homSol S, w ⬝ᵥ r ≠ 0 := by
    intro w hw
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨h1, h3, hl⟩ := (Finset.mem_filter.1 hA).2
    exact exists_homSol_pair S A h1 h3 hl
  have hcard : ((badSets S).image indV).card < 2 ^ m :=
    lt_of_le_of_lt (Finset.card_image_le.trans (card_badSets S)) hm
  obtain ⟨ρ, hρS, hρ⟩ := count_sep (homSol S) _ hW m hcard
  refine ⟨fun p k => ρ k p, fun q => ?_, fun A h1 h3 hsum => ?_⟩
  · funext k
    have := hρS k q
    simp only [lineVec, dotProduct, ite_mul, one_mul, zero_mul] at this
    rw [Finset.sum_ite_mem, Finset.univ_inter] at this
    simp only [Finset.sum_apply, Pi.zero_apply]; exact this
  · by_contra hl
    obtain ⟨k, hk⟩ := hρ (indV A) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h3, hl⟩))
    apply hk
    have := congrFun hsum k
    simp only [indV, dotProduct, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simpa [Finset.sum_apply] using this

end PauliCtx.Hardness
