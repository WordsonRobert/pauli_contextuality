/-
GadgetEmbed.lean — item 6 (R34): the log-qubit Pauli realisation of the gadget system.

Qubits: m "Z-qubits" (the separating homogeneous solutions ζ of GadgetCount) and 2 qubits carrying a
Peres–Mermin square for the gadgets of equations with right-hand side 1. Every gadget point p gets the label
  x = (0 | τ(p).x),  z = (ζ(p) | τ(p).z).
  * `lab_inj`, `lab_ne_zero`, `closure_G` : distinct, non-zero labels; zero-sum triples are exactly gadget lines;
  * `lines_XG`, `sign_XG`                 : the induced configuration has exactly the gadget lines, same signs;
  * **`log_qubit_reduction`**             : for every E3 system S on ν variables and ε equations, and every m with
      (4|ν| + 21|ε| + 1)^3 < 2^m, there is an induced Pauli configuration on m + 2 qubits whose degree is OPT(S).
-/
import PauliContextuality.GadgetCount

set_option linter.unusedSectionVars false

namespace PauliCtx.Hardness

open Finset PauliCtx.Spectral Classical

/-! ### the Peres–Mermin square on two qubits -/

def vx (a b c d : F) : V 2 := (![a, b], ![c, d])

/-- XI IX XX / IZ ZI ZZ / XZ ZX YY, row-major -/
def pmL : Fin 9 → V 2 := ![vx 1 0 0 0, vx 0 1 0 0, vx 1 1 0 0, vx 0 0 0 1, vx 0 0 1 0, vx 0 0 1 1,
  vx 1 0 0 1, vx 0 1 1 0, vx 1 1 1 1]

/-- the grid point each auxiliary slot copies along its chain -/
def auxSrc : Fin 21 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 4, 8]

def tauLoc (b : F) : Slot → V 2 := Sum.elim (fun _ => 0) (fun k => if b = 1 then pmL (auxSrc k) else 0)

theorem tauLoc_sum : ∀ (b : F) (j : Fin 18), tauLoc b (gvar j 2) = tauLoc b (gvar j 0) + tauLoc b (gvar j 1) := by
  decide
theorem tauLoc_comm : ∀ (b : F) (j : Fin 18), omega (tauLoc b (gvar j 0)) (tauLoc b (gvar j 1)) = 0 := by
  decide
theorem tauLoc_sgn : ∀ (b : F) (j : Fin 18), sgnF (tauLoc b (gvar j 0), tauLoc b (gvar j 1)) = grhs j b := by
  decide

theorem F_sum3 : ∀ a b c : F, a + (b + c) = 0 → c = a + b := by decide
theorem F_sum3' : ∀ x y : F, x + (y + (x + y)) = 0 := by decide

/-! ### labels on m + 2 qubits -/

abbrev Qg (m : ℕ) := Fin m ⊕ Fin 2
abbrev LG (m : ℕ) := (Qg m → F) × (Qg m → F)

def omegaG {m : ℕ} (a b : LG m) : F := ∑ q, (a.1 q * b.2 q + a.2 q * b.1 q)
def ycountG {m : ℕ} (a : LG m) : ℕ := (univ.filter (fun q => a.1 q = 1 ∧ a.2 q = 1)).card
def zxG {m : ℕ} (a b : LG m) : F := ∑ q, a.2 q * b.1 q

noncomputable def qeG (m : ℕ) : Fin (Fintype.card (Qg m)) ≃ Qg m := (Fintype.equivFin (Qg m)).symm

noncomputable def toVG {m : ℕ} (L : LG m) : V (Fintype.card (Qg m)) := (L.1 ∘ qeG m, L.2 ∘ qeG m)

theorem toVG_add {m : ℕ} (L L' : LG m) : toVG (L + L') = toVG L + toVG L' := rfl

theorem toVG_inj {m : ℕ} : Function.Injective (toVG (m := m)) := by
  intro L L' h
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · have := congrFun h1 ((qeG m).symm q); simpa [toVG] using this
  · have := congrFun h2 ((qeG m).symm q); simpa [toVG] using this

theorem omega_toVG {m : ℕ} (L L' : LG m) : omega (toVG L) (toVG L') = omegaG L L' := by
  unfold omega omegaG toVG; exact Fintype.sum_equiv (qeG m) _ _ (fun _ => rfl)

theorem dot_toVG {m : ℕ} (L L' : LG m) : dot (toVG L).2 (toVG L').1 = zxG L L' := by
  unfold dot zxG toVG; exact Fintype.sum_equiv (qeG m) _ _ (fun _ => rfl)

theorem ycount_toVG {m : ℕ} (L : LG m) : ycount (toVG L) = ycountG L := by
  unfold ycount ycountG toVG
  rw [Finset.card_filter, Finset.card_filter]
  exact Fintype.sum_equiv (qeG m) _ _ (fun _ => rfl)

theorem sgnF_toVG {m : ℕ} (L L' : LG m) :
    sgnF (toVG L, toVG L') = if (ycountG L : ZMod 4) + ycountG L' + dbl (zxG L L') - ycountG (L + L') = 0
      then 0 else 1 := by
  unfold sgnF ph
  simp only
  rw [ycount_toVG, ycount_toVG, dot_toVG, ← toVG_add, ycount_toVG]

/-- the label of a point with Z-part ζ ∈ F^m and two-qubit part τ -/
def labG {m : ℕ} (ζ : Fin m → F) (τ : V 2) : LG m := (Sum.elim (fun _ => 0) τ.1, Sum.elim ζ τ.2)

theorem labG_add {m : ℕ} (ζ ζ' : Fin m → F) (τ τ' : V 2) : labG ζ τ + labG ζ' τ' = labG (ζ + ζ') (τ + τ') := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;> rcases q with k | t <;> simp [labG]

theorem omegaG_labG {m : ℕ} (ζ ζ' : Fin m → F) (τ τ' : V 2) : omegaG (labG ζ τ) (labG ζ' τ') = omega τ τ' := by
  unfold omegaG omega labG; rw [Fintype.sum_sum_type]; simp

theorem zxG_labG {m : ℕ} (ζ ζ' : Fin m → F) (τ τ' : V 2) : zxG (labG ζ τ) (labG ζ' τ') = dot τ.2 τ'.1 := by
  unfold zxG dot labG; rw [Fintype.sum_sum_type]; simp

theorem ycountG_labG {m : ℕ} (ζ : Fin m → F) (τ : V 2) : ycountG (labG ζ τ) = ycount τ := by
  unfold ycountG ycount labG
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, false_and, if_false, Finset.sum_const_zero, zero_add]
  rfl

theorem sgnF_labG {m : ℕ} (ζ ζ' : Fin m → F) (τ τ' : V 2) :
    sgnF (toVG (labG ζ τ), toVG (labG ζ' τ')) = sgnF (τ, τ') := by
  rw [sgnF_toVG, labG_add, ycountG_labG, ycountG_labG, ycountG_labG, zxG_labG]
  rfl

/-! ### the realisation -/

variable {ν ε : Type} [Fintype ν] [DecidableEq ν] [Fintype ε] [DecidableEq ε] (S : E3 ν ε)

/-- two-qubit part of a gadget point -/
def tauG : GV ν ε → V 2 := Sum.elim (fun _ => 0) (fun p => tauLoc (S.rhs p.1) (Sum.inr p.2))

theorem tauG_slot (e : ε) (s : Slot) : tauG S (slotMap S e s) = tauLoc (S.rhs e) s := by
  rcases s with ⟨i, r⟩ | k <;> rfl

variable {m : ℕ} (ζ : GV ν ε → Fin m → F)

noncomputable def labS (p : GV ν ε) : LG m := labG (ζ p) (tauG S p)

variable (hζ : (∀ q, ∑ p ∈ gset S q, ζ p = 0) ∧
  ∀ A : Finset (GV ν ε), 1 ≤ A.card → A.card ≤ 3 → ∑ p ∈ A, ζ p = 0 → A ∈ (PsiG S).lines)

include hζ

theorem zeta_inj : Function.Injective ζ := by
  intro p p' h
  by_contra hne
  have hl := hζ.2 {p, p'} (by simp [hne]) (by rw [Finset.card_pair hne]; norm_num)
    (by rw [Finset.sum_pair hne, h]; funext k; exact add_self_F _)
  rw [PsiG_lines] at hl
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hl
  have := card_gset S q; rw [hq, Finset.card_pair hne] at this; omega

theorem zeta_ne_zero (p : GV ν ε) : ζ p ≠ 0 := by
  intro h
  have hl := hζ.2 {p} (by simp) (by simp) (by simp [h])
  rw [PsiG_lines] at hl
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hl
  have := card_gset S q; rw [hq, Finset.card_singleton] at this; omega

theorem labS_inj : Function.Injective (labS S ζ) := by
  intro p p' h
  apply zeta_inj S ζ hζ
  funext k
  have := congrFun (congrArg Prod.snd h) (Sum.inl k)
  simpa [labS, labG] using this

theorem labS_ne_zero (p : GV ν ε) : labS S ζ p ≠ 0 := by
  intro h
  apply zeta_ne_zero S ζ hζ p
  funext k
  have := congrFun (congrArg Prod.snd h) (Sum.inl k)
  simpa [labS, labG] using this

/-- the embedding into Pauli labels -/
noncomputable def embG : GV ν ε ↪ V (Fintype.card (Qg m)) :=
  ⟨fun p => toVG (labS S ζ p), fun p p' h => labS_inj S ζ hζ (toVG_inj h)⟩

noncomputable def XG : Finset (V (Fintype.card (Qg m))) := univ.map (embG S ζ hζ)

theorem zero_not_mem_XG : (0 : V (Fintype.card (Qg m))) ∉ XG S ζ hζ := by
  intro h
  obtain ⟨p, -, hp⟩ := Finset.mem_map.1 h
  exact labS_ne_zero S ζ hζ p (toVG_inj (hp.trans rfl))

theorem embG_apply (p : GV ν ε) : embG S ζ hζ p = toVG (labS S ζ p) := rfl

/-- the three points of a gadget line, in gadget order, with the third the sum of the first two -/
theorem line_lab (q : ε × Fin 18) :
    labS S ζ ((gadSys S).var q 2) = labS S ζ ((gadSys S).var q 0) + labS S ζ ((gadSys S).var q 1) := by
  have hsum := hζ.1 q
  rw [gset_eq] at hsum
  have h01 : (gadSys S).var q 0 ≠ (gadSys S).var q 1 := fun h => by
    have := (gadSys S).inj q h; exact absurd this (by decide)
  have h02 : (gadSys S).var q 0 ≠ (gadSys S).var q 2 := fun h => by
    have := (gadSys S).inj q h; exact absurd this (by decide)
  have h12 : (gadSys S).var q 1 ≠ (gadSys S).var q 2 := fun h => by
    have := (gadSys S).inj q h; exact absurd this (by decide)
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at hsum
  have hz : ζ ((gadSys S).var q 2) = ζ ((gadSys S).var q 0) + ζ ((gadSys S).var q 1) := by
    funext k
    have := congrFun hsum k
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    exact F_sum3 _ _ _ this
  unfold labS
  rw [labG_add, hz]
  congr 1
  simp only [gadSys, tauG_slot]
  exact tauLoc_sum _ _

theorem lineG_comm (q : ε × Fin 18) :
    omega (toVG (labS S ζ ((gadSys S).var q 0))) (toVG (labS S ζ ((gadSys S).var q 1))) = 0 := by
  rw [omega_toVG]; unfold labS; rw [omegaG_labG]
  simp only [gadSys, tauG_slot]; exact tauLoc_comm _ _

theorem lineG_sgn (q : ε × Fin 18) :
    sgnF (toVG (labS S ζ ((gadSys S).var q 0)), toVG (labS S ζ ((gadSys S).var q 1))) = (gadSys S).rhs q := by
  unfold labS; rw [sgnF_labG]
  simp only [gadSys, tauG_slot]; exact tauLoc_sgn _ _

theorem gset_map (q : ε × Fin 18) :
    (gset S q).map (embG S ζ hζ) = tri (embG S ζ hζ ((gadSys S).var q 0), embG S ζ hζ ((gadSys S).var q 1)) := by
  rw [gset_eq]
  simp only [Finset.map_insert, Finset.map_singleton, tri, embG_apply]
  rw [line_lab S ζ hζ q, toVG_add]

theorem line_OP (q : ε × Fin 18) :
    (embG S ζ hζ ((gadSys S).var q 0), embG S ζ hζ ((gadSys S).var q 1)) ∈ OP (XG S ζ hζ) := by
  refine mem_OP.2 ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), Finset.mem_map_of_mem _ (Finset.mem_univ _),
    lineG_comm S ζ hζ q, ?_⟩
  rw [embG_apply, embG_apply, ← toVG_add, ← line_lab S ζ hζ q]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ _)

/-- **the induced configuration has exactly the gadget lines** -/
theorem lines_XG :
    (configX (XG S ζ hζ) (zero_not_mem_XG S ζ hζ)).lines = (PsiG S).lines.image (fun l => l.map (embG S ζ hζ)) := by
  ext L
  constructor
  · intro hL
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hL
    have hLn := isLine_of_OP (zero_not_mem_XG S ζ hζ) hp
    obtain ⟨h1, h2, -, h4⟩ := mem_OP.1 hp
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h1
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h2
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 h4
    have hab : a ≠ b := fun h => hLn.ne_ab (by rw [← ha, ← hb, h])
    have hac : a ≠ c := fun h => hLn.ne_ac (by rw [← hc, ← h, ha])
    have hbc : b ≠ c := fun h => hLn.ne_bc (by rw [← hc, ← h, hb])
    have hcab : labS S ζ c = labS S ζ a + labS S ζ b := toVG_inj (by
      rw [toVG_add]; show embG S ζ hζ c = embG S ζ hζ a + embG S ζ hζ b; rw [hc, ha, hb])
    have hz : ∑ p ∈ ({a, b, c} : Finset (GV ν ε)), ζ p = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      have := congrArg Prod.snd hcab
      funext k
      have hk := congrFun this (Sum.inl k)
      simp only [labS, labG, Prod.snd_add, Pi.add_apply, Sum.elim_inl] at hk
      simp only [Pi.add_apply, Pi.zero_apply]
      rw [hk]; exact F_sum3' _ _
    have hcard : ({a, b, c} : Finset (GV ν ε)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hl := hζ.2 _ (by omega) (by omega) hz
    refine Finset.mem_image.2 ⟨_, hl, ?_⟩
    simp only [Finset.map_insert, Finset.map_singleton, tri]
    rw [ha, hb, hc]
  · intro hL
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hL
    rw [PsiG_lines] at hl
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hl
    rw [gset_map S ζ hζ q]
    exact Finset.mem_image_of_mem _ (line_OP S ζ hζ q)

/-- **the signs agree** -/
theorem sign_XG (q : ε × Fin 18) :
    (configX (XG S ζ hζ) (zero_not_mem_XG S ζ hζ)).sign ((gset S q).map (embG S ζ hζ)) = (gadSys S).rhs q := by
  rw [gset_map S ζ hζ q, configX_sign _ (line_OP S ζ hζ q), embG_apply, embG_apply]
  exact lineG_sgn S ζ hζ q

omit hζ in
/-- **Log-qubit reduction (item 6).** For every E3 system and every m with (4|ν| + 21|ε| + 1)^3 < 2^m there is an
induced Pauli configuration on m + 2 qubits whose contextuality degree equals OPT(S). -/
theorem log_qubit_reduction (m : ℕ) (hm : (4 * Fintype.card ν + 21 * Fintype.card ε + 1) ^ 3 < 2 ^ m) :
    ∃ (X : Finset (V (m + 2))) (h0 : (0 : V (m + 2)) ∉ X),
      X.card = 4 * Fintype.card ν + 21 * Fintype.card ε ∧ (configX X h0).deg = S.toSys.opt := by
  have hGV : Fintype.card (GV ν ε) = 4 * Fintype.card ν + 21 * Fintype.card ε := by
    simp [GV, Fintype.card_sum, Fintype.card_prod]; ring
  obtain ⟨ζ, hζ⟩ := exists_zeta S m (by rw [hGV]; exact hm)
  have hN : Fintype.card (Qg m) = m + 2 := by simp [Qg]
  have hdeg := deg_realize S (embG S ζ hζ) (XG S ζ hζ) (zero_not_mem_XG S ζ hζ) (lines_XG S ζ hζ) (sign_XG S ζ hζ)
  have hcard : (XG S ζ hζ).card = 4 * Fintype.card ν + 21 * Fintype.card ε := by
    rw [XG, Finset.card_map, Finset.card_univ, hGV]
  have key : ∃ (X : Finset (V (Fintype.card (Qg m)))) (h0 : (0 : V (Fintype.card (Qg m))) ∉ X),
      X.card = 4 * Fintype.card ν + 21 * Fintype.card ε ∧ (configX X h0).deg = S.toSys.opt :=
    ⟨XG S ζ hζ, zero_not_mem_XG S ζ hζ, hcard, hdeg⟩
  rw [hN] at key
  exact key

end PauliCtx.Hardness
