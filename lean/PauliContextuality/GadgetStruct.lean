/-
GadgetStruct.lean — item 6 (R34): the structure lemma for the gadget system of any E3 system.
`wT_structure`: a nonzero sum of gadget line vectors with at most 3 nonzero coordinates is a single line vector.
-/
import PauliContextuality.GadgetSep

set_option linter.unusedSectionVars false

namespace PauliCtx.Hardness

open Finset

variable {ν ε : Type} [Fintype ν] [DecidableEq ν] [Fintype ε] [DecidableEq ε] (S : E3 ν ε)

/-- indicator vector of a gadget line -/
def lineVec (q : ε × Fin 18) : GV ν ε → F := fun p => if p ∈ gset S q then 1 else 0

/-- the lines of gadget `e` that lie in `T` -/
def Tsl (T : Finset (ε × Fin 18)) (e : ε) : Finset (Fin 18) := univ.filter (fun j => (e, j) ∈ T)

def wT (T : Finset (ε × Fin 18)) : GV ν ε → F := ∑ q ∈ T, lineVec S q

def suppV (w : GV ν ε → F) : Finset (GV ν ε) := univ.filter (fun p => w p ≠ 0)

theorem mem_gset_inr (e e' : ε) (j : Fin 18) (k : Fin 21) :
    (Sum.inr (e', k) : GV ν ε) ∈ gset S (e, j) ↔ e' = e ∧ ∃ i, gvar j i = Sum.inr k := by
  simp only [gset, Finset.mem_image, Finset.mem_univ, true_and, gadSys, slotMap]
  constructor
  · rintro ⟨i, hi⟩
    rcases h : gvar j i with p | k' <;> rw [h] at hi <;> simp at hi
    exact ⟨hi.1.symm, i, by rw [h, hi.2]⟩
  · rintro ⟨rfl, i, hi⟩; exact ⟨i, by rw [hi]; rfl⟩

theorem mem_gset_inl (e : ε) (j : Fin 18) (v : ν) (r : Fin 4) :
    (Sum.inl (v, r) : GV ν ε) ∈ gset S (e, j) ↔ ∃ i, S.var e i = v ∧ ∃ i', gvar j i' = Sum.inl (i, r) := by
  simp only [gset, Finset.mem_image, Finset.mem_univ, true_and, gadSys, slotMap]
  constructor
  · rintro ⟨i', hi⟩
    rcases h : gvar j i' with ⟨i, r'⟩ | k' <;> rw [h] at hi <;> simp at hi
    exact ⟨i, hi.1, i', by rw [h, hi.2]⟩
  · rintro ⟨i, rfl, i', hi'⟩; exact ⟨i', by rw [hi']; rfl⟩

theorem sum_T_split (T : Finset (ε × Fin 18)) (h : ε × Fin 18 → F) :
    ∑ q ∈ T, h q = ∑ e, ∑ j ∈ Tsl T e, h (e, j) := by
  calc ∑ q ∈ T, h q = ∑ q, if q ∈ T then h q else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext q; simp
    _ = ∑ e, ∑ j, if (e, j) ∈ T then h (e, j) else 0 := Fintype.sum_prod_type _
    _ = ∑ e, ∑ j ∈ Tsl T e, h (e, j) := by simp only [Tsl, Finset.sum_filter]

theorem wT_aux (T : Finset (ε × Fin 18)) (e : ε) (k : Fin 21) :
    wT S T (Sum.inr (e, k)) = auxS (Tsl T e) k := by
  unfold wT auxS
  rw [Finset.sum_apply, sum_T_split]
  rw [Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lineVec, mem_gset_inr, true_and]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [lineVec, mem_gset_inr]
    rw [if_neg]; rintro ⟨h, -⟩; exact he' h.symm
  · simp

theorem ite_exists_inj (g : Fin 3 → ν) (hg : Function.Injective g) (v : ν) (P : Fin 3 → Prop)
    [DecidablePred P] :
    (if ∃ i, g i = v ∧ P i then (1 : F) else 0) = ∑ i, if g i = v then (if P i then 1 else 0) else 0 := by
  by_cases h : ∃ i, g i = v
  · obtain ⟨i0, hi0⟩ := h
    rw [Finset.sum_eq_single i0]
    · rw [if_pos hi0]
      by_cases hp : P i0
      · rw [if_pos hp, if_pos ⟨i0, hi0, hp⟩]
      · rw [if_neg hp, if_neg]
        rintro ⟨i, hi, hpi⟩
        exact hp (hg (hi.trans hi0.symm) ▸ hpi)
    · intro i _ hi
      rw [if_neg]; intro h'; exact hi (hg (h'.trans hi0.symm))
    · simp
  · push Not at h
    rw [if_neg (by rintro ⟨i, hi, -⟩; exact h i hi)]
    symm; exact Finset.sum_eq_zero fun i _ => by rw [if_neg (h i)]

theorem wT_tgt (T : Finset (ε × Fin 18)) (v : ν) (r : Fin 4) :
    wT S T (Sum.inl (v, r)) = ∑ e, ∑ i, if S.var e i = v then tgtS (Tsl T e) i r else 0 := by
  unfold wT tgtS
  rw [Finset.sum_apply, sum_T_split]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [lineVec, mem_gset_inl]
  rw [Finset.sum_congr rfl fun j _ => ite_exists_inj _ (S.inj e) v _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : S.var e i = v <;> simp [hv]

/-- gadget `e` meets `T` in a proper nonempty set of lines -/
def partialG (T : Finset (ε × Fin 18)) (e : ε) : Prop := Tsl T e ≠ ∅ ∧ Tsl T e ≠ univ

instance (T : Finset (ε × Fin 18)) (e : ε) : Decidable (partialG T e) := by unfold partialG; infer_instance

theorem auxS_not_partial {T : Finset (ε × Fin 18)} {e : ε} (h : ¬ partialG T e) (k : Fin 21) :
    auxS (Tsl T e) k = 0 := by
  unfold partialG at h; push Not at h
  by_cases hu : Tsl T e = ∅
  · rw [hu, auxS_empty]
  · rw [h (Finset.nonempty_iff_ne_empty.2 hu), auxS_univ]

theorem tgtS_not_partial {T : Finset (ε × Fin 18)} {e : ε} (h : ¬ partialG T e) (i : Fin 3) (r : Fin 4) :
    tgtS (Tsl T e) i r = if Tsl T e = univ then 1 else 0 := by
  unfold partialG at h; push Not at h
  by_cases hu : Tsl T e = ∅
  · rw [hu, tgtS_empty, if_neg]; intro h'
    have := Finset.mem_univ (0 : Fin 18); rw [← h'] at this; simp at this
  · rw [h (Finset.nonempty_iff_ne_empty.2 hu), tgtS_univ, if_pos rfl]

/-- parity of the full gadgets containing `v` -/
def blk (T : Finset (ε × Fin 18)) (v : ν) : F :=
  ∑ e, ∑ i, if S.var e i = v ∧ Tsl T e = univ then 1 else 0

theorem wT_copy (T : Finset (ε × Fin 18)) (v : ν) (r : Fin 4) :
    wT S T (Sum.inl (v, r)) =
      blk S T v + ∑ e, ∑ i, if S.var e i = v ∧ partialG T e then tgtS (Tsl T e) i r else 0 := by
  rw [wT_tgt, blk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hv : S.var e i = v
  · by_cases hp : partialG T e
    · have hu : Tsl T e ≠ univ := hp.2
      simp [hv, hp, hu]
    · rw [tgtS_not_partial hp]; simp [hv, hp]
  · simp [hv]

def auxSet (T : Finset (ε × Fin 18)) (e : ε) : Finset (GV ν ε) :=
  (univ.filter (fun k => auxS (Tsl T e) k ≠ 0)).image (fun k => Sum.inr (e, k))

theorem card_auxSet (T : Finset (ε × Fin 18)) (e : ε) :
    (auxSet (ν := ν) T e).card = auxW (Tsl T e) := by
  unfold auxSet auxW
  exact Finset.card_image_of_injective _ (fun k k' h => by simpa using h)

theorem auxSet_sub (T : Finset (ε × Fin 18)) (e : ε) : auxSet T e ⊆ suppV (wT S T) := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and, wT_aux]
  simpa using hk

def blockSet (v : ν) : Finset (GV ν ε) := univ.image (fun r => Sum.inl (v, r))

theorem card_blockSet (v : ν) : (blockSet (ε := ε) v).card = 4 := by
  unfold blockSet
  rw [Finset.card_image_of_injective _ (fun r r' h => by simpa using h)]; simp

/-- **Structure lemma.** A nonzero sum of gadget line vectors with at most three nonzero coordinates is a line vector. -/
theorem wT_structure (T : Finset (ε × Fin 18)) (hne : wT S T ≠ 0) (hw : (suppV (wT S T)).card ≤ 3) :
    ∃ q, wT S T = lineVec S q := by
  -- at most one partial gadget
  have huniq : ∀ e1 e2, partialG T e1 → partialG T e2 → e1 = e2 := by
    intro e1 e2 h1 h2
    by_contra hne'
    have hd : Disjoint (auxSet (ν := ν) T e1) (auxSet T e2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨k', -, hk'⟩ := Finset.mem_image.1 hp2
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hk'
      exact hne' hk'.1.symm
    have hsub := Finset.union_subset (auxSet_sub S T e1) (auxSet_sub S T e2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, card_auxSet, card_auxSet] at hc
    have := gad_aux_two _ h1.1 h1.2
    have := gad_aux_two _ h2.1 h2.2
    omega
  -- a nonzero block costs four coordinates
  have hblock : ∀ v, (∀ r, wT S T (Sum.inl (v, r)) = blk S T v) → blk S T v = 0 := by
    intro v hv
    by_contra hb
    have hsub : blockSet (ε := ε) v ⊆ suppV (wT S T) := by
      intro p hp
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hp
      simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and, hv r]; exact hb
    have := Finset.card_le_card hsub
    rw [card_blockSet] at this; omega
  by_cases hP : ∃ e0, partialG T e0
  · obtain ⟨e0, he0⟩ := hP
    have hother : ∀ e, e ≠ e0 → ¬ partialG T e := fun e he hp => he (huniq e e0 hp he0)
    set U := Tsl T e0 with hUdef
    set f : Fin 3 → F := fun i => blk S T (S.var e0 i) with hfdef
    have hcopy0 : ∀ i r, wT S T (Sum.inl (S.var e0 i, r)) = f i + tgtS U i r := by
      intro i r
      rw [wT_copy, Finset.sum_eq_single e0, Finset.sum_eq_single i]
      · rw [if_pos ⟨rfl, he0⟩]
      · intro i' _ hi'; rw [if_neg]; rintro ⟨h, -⟩; exact hi' (S.inj e0 h)
      · simp
      · intro e _ he
        exact Finset.sum_eq_zero fun i' _ => by rw [if_neg]; rintro ⟨-, h⟩; exact hother e he h
      · simp
    have hcopy1 : ∀ v, (∀ i, S.var e0 i ≠ v) → ∀ r, wT S T (Sum.inl (v, r)) = blk S T v := by
      intro v hv r
      rw [wT_copy, Finset.sum_eq_zero, add_zero]
      intro e _
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; rintro ⟨h1, h2⟩
      by_cases he : e = e0
      · subst he; exact hv i h1
      · exact hother e he h2
    have houter : ∀ v, (∀ i, S.var e0 i ≠ v) → blk S T v = 0 := fun v hv => hblock v (hcopy1 v hv)
    -- the weight inside gadget e0
    let tgtSet : Finset (GV ν ε) := univ.biUnion (fun i : Fin 3 =>
      (univ.filter (fun r => tgtS U i r + f i ≠ 0)).image (fun r => Sum.inl (S.var e0 i, r)))
    have hcardT : tgtSet.card = tgtW U f := by
      rw [Finset.card_biUnion]
      · unfold tgtW
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.card_image_of_injective _ (fun r r' h => by simpa using h)
      · intro i _ i' _ hii'
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp hp'
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨r', -, h⟩ := Finset.mem_image.1 hp'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        exact hii' (S.inj e0 h.1).symm
    have hsubT : tgtSet ⊆ suppV (wT S T) := by
      intro p hp
      obtain ⟨i, -, hp⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [suppV, Finset.mem_filter, Finset.mem_univ, true_and, hcopy0, add_comm (f i)]
      exact hr
    have hdisj : Disjoint (auxSet (ν := ν) T e0) tgtSet := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨i, -, hp'⟩ := Finset.mem_biUnion.1 hp'
      obtain ⟨r, -, h⟩ := Finset.mem_image.1 hp'
      simp at h
    have hwt : auxW U + tgtW U f ≤ 3 := by
      have hc := Finset.card_le_card (Finset.union_subset (auxSet_sub S T e0) hsubT)
      rw [Finset.card_union_of_disjoint hdisj, card_auxSet, hcardT, ← hUdef] at hc
      omega
    obtain ⟨j, hj⟩ := gad_weight_three U f he0.1 he0.2 hwt
    -- the line vector of (e0, j) at the copies of e0's variables
    have hline_tgt : ∀ i r, lineVec S (e0, j) (Sum.inl (S.var e0 i, r)) =
        if ∃ i', gvar j i' = Sum.inl (i, r) then 1 else 0 := by
      intro i r
      simp only [lineVec, mem_gset_inl]
      congr 1; apply propext
      constructor
      · rintro ⟨i'', h, hh⟩; rwa [S.inj e0 h] at hh
      · exact fun hh => ⟨i, rfl, hh⟩
    have hsingle_t : ∀ i r, tgtS {j} i r = if ∃ i', gvar j i' = Sum.inl (i, r) then 1 else 0 := by
      intro i r; simp only [tgtS, Finset.sum_singleton]
    have hsingle_a : ∀ k, auxS {j} k = if ∃ i, gvar j i = Sum.inr k then 1 else 0 := by
      intro k; simp only [auxS, Finset.sum_singleton]
    have herase_t : ∀ i r, 1 + tgtS (univ.erase j) i r = tgtS {j} i r := by
      intro i r
      have h := tgtS_univ i r
      unfold tgtS at h ⊢
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      rw [Finset.sum_singleton]
      generalize (∑ x ∈ univ.erase j, if ∃ i', gvar x i' = Sum.inl (i, r) then (1 : F) else 0) = a at h ⊢
      generalize (if ∃ i', gvar j i' = Sum.inl (i, r) then (1 : F) else 0) = b at h ⊢
      revert a b; decide
    have herase_a : ∀ k, auxS (univ.erase j) k = auxS {j} k := by
      intro k
      have h := auxS_univ k
      unfold auxS at h ⊢
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
      rw [Finset.sum_singleton]
      generalize (∑ x ∈ univ.erase j, if ∃ i, gvar x i = Sum.inr k then (1 : F) else 0) = a at h ⊢
      generalize (if ∃ i, gvar j i = Sum.inr k then (1 : F) else 0) = b at h ⊢
      revert a b; decide
    refine ⟨(e0, j), funext ?_⟩
    rintro (⟨v, r⟩ | ⟨e, k⟩)
    · by_cases hv : ∃ i, S.var e0 i = v
      · obtain ⟨i, rfl⟩ := hv
        rw [hcopy0, hline_tgt, ← hsingle_t]
        rcases hj with ⟨hU, hf⟩ | ⟨hU, hf⟩
        · rw [hU, show f i = 0 from congrFun hf i, zero_add]
        · rw [hU, show f i = 1 from congrFun hf i, herase_t]
      · push Not at hv
        rw [hcopy1 v hv, houter v hv]
        simp only [lineVec, mem_gset_inl]
        rw [if_neg]; rintro ⟨i, h, -⟩; exact hv i h
    · rw [wT_aux]
      by_cases he : e = e0
      · subst he
        simp only [lineVec, mem_gset_inr, true_and]
        rw [← hsingle_a]
        rcases hj with ⟨hU, -⟩ | ⟨hU, -⟩
        · rw [← hUdef, hU]
        · rw [← hUdef, hU, herase_a]
      · rw [auxS_not_partial (hother e he)]
        simp only [lineVec, mem_gset_inr]
        rw [if_neg]; rintro ⟨h, -⟩; exact he h
  · push Not at hP
    have hnp : ∀ e, ¬ partialG T e := hP
    exfalso
    apply hne
    funext p
    rcases p with ⟨v, r⟩ | ⟨e, k⟩
    · have hv : ∀ r, wT S T (Sum.inl (v, r)) = blk S T v := by
        intro r
        rw [wT_copy, Finset.sum_eq_zero, add_zero]
        intro e _; exact Finset.sum_eq_zero fun i _ => by rw [if_neg]; rintro ⟨-, h⟩; exact hnp e h
      rw [hv r, hblock v hv]; rfl
    · rw [wT_aux, auxS_not_partial (hnp e)]; rfl

end PauliCtx.Hardness
