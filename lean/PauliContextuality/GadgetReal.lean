/-
GadgetReal.lean — item 6 (R31): the abstract gadget configuration Ψ(S) and its Pauli realisations.

  * `PsiG S`          : the configuration on the gadget variables whose lines are the 18·|E| gadget equations,
                       with the gadget right-hand sides as signs.
  * `gset_inj`       : distinct gadget equations have distinct variable sets.
  * `deg_PsiG`        : deg Ψ(S) = OPT(S)   (with `gad_opt`).
  * `deg_realize`    : if an injective map e of the gadget variables into N-qubit Pauli labels makes the induced
                       configuration of its image have exactly the lines e(Ψ) with the same signs, its degree is
                       OPT(S). This is the statement the log-qubit construction instantiates (paper + computer).
-/
import PauliContextuality.GadgetLog
import PauliContextuality.Transfer
import PauliContextuality.GeoBounds

namespace PauliCtx.Hardness

open Config

theorem gvar_has_aux (j : Fin 18) : ∃ i k, gvar j i = Sum.inr k := by revert j; decide

theorem gvar_set_inj (j j' : Fin 18)
    (h : Finset.univ.image (gvar j) = Finset.univ.image (gvar j')) : j = j' := by
  revert j j'; decide

variable {ν ε : Type} [Fintype ν] [DecidableEq ν] [Fintype ε] [DecidableEq ε]

abbrev GV (ν ε : Type) := (ν × Fin 4) ⊕ (ε × Fin 21)

def gset (S : E3 ν ε) (q : ε × Fin 18) : Finset (GV ν ε) := Finset.univ.image ((gadSys S).var q)

theorem gset_eq (S : E3 ν ε) (q : ε × Fin 18) :
    gset S q = {(gadSys S).var q 0, (gadSys S).var q 1, (gadSys S).var q 2} := by
  ext x; simp [gset, Fin.exists_fin_succ, eq_comm, or_assoc]

theorem card_gset (S : E3 ν ε) (q : ε × Fin 18) : (gset S q).card = 3 := by
  rw [gset, Finset.card_image_of_injective _ ((gadSys S).inj q)]; simp

theorem gset_inj (S : E3 ν ε) : Function.Injective (gset S) := by
  rintro ⟨e, j⟩ ⟨e', j'⟩ h
  obtain ⟨i, k, hk⟩ := gvar_has_aux j
  have hmem : (Sum.inr (e, k) : GV ν ε) ∈ gset S (e', j') := by
    rw [← h]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by simp [gadSys, hk, slotMap]⟩
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hmem
  have hee : e' = e := by
    simp only [gadSys, slotMap] at hi'
    rcases hs : gvar j' i' with p | k' <;> rw [hs] at hi' <;> simp at hi'
    exact hi'.1
  rw [hee] at h ⊢
  have himg : Finset.univ.image (gvar j) = Finset.univ.image (gvar j') := by
    have h' : (Finset.univ.image (gvar j)).map ⟨slotMap S e, slotMap_inj S e⟩ =
        (Finset.univ.image (gvar j')).map ⟨slotMap S e, slotMap_inj S e⟩ := by
      simp only [Finset.map_eq_image, Finset.image_image]
      exact h
    exact Finset.map_injective _ h'
  rw [gvar_set_inj j j' himg]

/-- **the abstract gadget configuration** -/
noncomputable def PsiG (S : E3 ν ε) : Config (GV ν ε) where
  lines := Finset.univ.image (gset S)
  sign := fun l => if ∃ q, gset S q = l ∧ (gadSys S).rhs q = 1 then 1 else 0
  three := by
    intro l hl
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hl
    exact card_gset S q

theorem PsiG_lines (S : E3 ν ε) : (PsiG S).lines = Finset.univ.image (gset S) := rfl

theorem PsiG_sign (S : E3 ν ε) (q : ε × Fin 18) : (PsiG S).sign (gset S q) = (gadSys S).rhs q := by
  show (if ∃ q', gset S q' = gset S q ∧ (gadSys S).rhs q' = 1 then 1 else 0) = _
  by_cases h : (gadSys S).rhs q = 1
  · rw [if_pos ⟨q, rfl, h⟩, h]
  · rw [if_neg]
    · have : ∀ x : F, x ≠ 1 → x = 0 := by decide
      exact (this _ h).symm
    · rintro ⟨q', hq', h1⟩
      rw [gset_inj S hq'] at h1; exact h h1

theorem PsiG_viol (S : E3 ν ε) (y : GV ν ε → F) :
    ((PsiG S).violated y).card = (gadSys S).toSys.viol y := by
  unfold violated GSys.viol
  have : (PsiG S).lines.filter ((PsiG S).Violated y) =
      (Finset.univ.filter (fun q => (∑ v ∈ (gadSys S).toSys.eqs q, y v) + (gadSys S).toSys.rhs q ≠ 0)).image
        (gset S) := by
    ext l
    rw [PsiG_lines]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨q, rfl⟩, hv⟩
      refine ⟨q, ?_, rfl⟩
      unfold Violated at hv
      rw [PsiG_sign] at hv
      have he : (gadSys S).toSys.eqs q = gset S q := (gset_eq S q).symm
      rw [he]; exact hv
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q, rfl⟩, ?_⟩
      unfold Violated
      rw [PsiG_sign]
      have he : (gadSys S).toSys.eqs q = gset S q := (gset_eq S q).symm
      rw [he] at hq; exact hq
  rw [this, Finset.card_image_of_injective _ (gset_inj S)]

/-- **deg Ψ(S) = OPT(S).** -/
theorem deg_PsiG (S : E3 ν ε) : (PsiG S).deg = S.toSys.opt := by
  rw [← gad_opt S]
  apply le_antisymm
  · obtain ⟨y, hy⟩ := (gadSys S).toSys.exists_opt
    rw [← hy, ← PsiG_viol]; exact (PsiG S).deg_le y
  · obtain ⟨y, hy⟩ := (PsiG S).exists_opt
    rw [← hy, PsiG_viol]; exact (gadSys S).toSys.opt_le y

/-- **Realisation theorem.** -/
theorem deg_realize {N : ℕ} (S : E3 ν ε) (e : GV ν ε ↪ PauliCtx.V N) (X : Finset (PauliCtx.V N))
    (h0 : (0 : PauliCtx.V N) ∉ X)
    (hD : (PauliCtx.Spectral.configX X h0).lines = (PsiG S).lines.image (fun l => l.map e))
    (hsign : ∀ q, (PauliCtx.Spectral.configX X h0).sign ((gset S q).map e) = (gadSys S).rhs q) :
    (PauliCtx.Spectral.configX X h0).deg = S.toSys.opt := by
  have hL : ∀ l ∈ (PsiG S).lines, l.map e ∈ (PauliCtx.Spectral.configX X h0).lines := by
    intro l hl; rw [hD]; exact Finset.mem_image_of_mem _ hl
  rw [← deg_comap _ e (PsiG S).lines hL hD, ← deg_PsiG S]
  refine PauliCtx.Spectral.deg_congr _ _ rfl fun l hl => ?_
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hl
  show (PauliCtx.Spectral.configX X h0).sign ((gset S q).map e) = (PsiG S).sign (gset S q)
  rw [hsign, PsiG_sign]

end PauliCtx.Hardness
