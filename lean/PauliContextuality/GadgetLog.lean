/-
GadgetLog.lean — item 6 of the seven-results run (R27): the XOR-level core of the log-qubit reduction.

Every equation x_a + x_b + x_c = β of an E3 system is replaced by a Peres–Mermin gadget on the four copies of each
of its variables: 12 target slots (copies), 21 auxiliary slots (9 grid points w_0..w_8 and 12 chain points), and
18 equations: 12 "split" equations {target, previous, chain point}, the 3 rows and the 3 columns of the grid
(with the chain ends in the columns); the right-hand side is β on the third column and 0 elsewhere.
Every auxiliary slot lies in exactly two gadget equations and every target slot in one, so the gadget equations
sum to the lifted target equation.

  * `gad_sum`   : Σ_j (gadget equation j) = Σ targets + β.
  * `gad_local` : for every auxiliary assignment the gadget costs at least [target violated], and the explicit
                  assignment `gwit` costs exactly that.
  * `gadSys`, `gad_opt` : the gadget system of an E3 system has the same OPT (no additive constant).
-/
import PauliContextuality.Hardness

namespace PauliCtx.Hardness

/-- local slots: target copies (position i, copy r) and auxiliary points -/
abbrev Slot := (Fin 3 × Fin 4) ⊕ Fin 21

def gvar : Fin 18 → Fin 3 → Slot :=
  ![![Sum.inl (0, 0), Sum.inr 0, Sum.inr 9],
    ![Sum.inl (0, 1), Sum.inr 1, Sum.inr 10],
    ![Sum.inl (0, 2), Sum.inr 2, Sum.inr 11],
    ![Sum.inl (0, 3), Sum.inr 3, Sum.inr 12],
    ![Sum.inl (1, 0), Sum.inr 4, Sum.inr 13],
    ![Sum.inl (1, 1), Sum.inr 5, Sum.inr 14],
    ![Sum.inl (1, 2), Sum.inr 6, Sum.inr 15],
    ![Sum.inl (1, 3), Sum.inr 7, Sum.inr 16],
    ![Sum.inl (2, 0), Sum.inr 8, Sum.inr 17],
    ![Sum.inl (2, 1), Sum.inr 9, Sum.inr 18],
    ![Sum.inl (2, 2), Sum.inr 13, Sum.inr 19],
    ![Sum.inl (2, 3), Sum.inr 17, Sum.inr 20],
    ![Sum.inr 0, Sum.inr 1, Sum.inr 2],
    ![Sum.inr 3, Sum.inr 4, Sum.inr 5],
    ![Sum.inr 6, Sum.inr 7, Sum.inr 8],
    ![Sum.inr 18, Sum.inr 12, Sum.inr 15],
    ![Sum.inr 10, Sum.inr 19, Sum.inr 16],
    ![Sum.inr 11, Sum.inr 14, Sum.inr 20]]
def gwit (t : Fin 3 → Fin 4 → F) (b : F) : Fin 21 → F :=
  ![(0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))),
    (0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3))),
    (b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3))),
    (0),
    (0),
    (0),
    (0),
    (0),
    (0),
    ((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0)),
    ((0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3))) + t (0) (1)),
    ((b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3))) + t (0) (2)),
    ((0) + t (0) (3)),
    ((0) + t (1) (0)),
    ((0) + t (1) (1)),
    ((0) + t (1) (2)),
    ((0) + t (1) (3)),
    ((0) + t (2) (0)),
    (((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0)) + t (2) (1)),
    (((0) + t (1) (0)) + t (2) (2)),
    (((0) + t (2) (0)) + t (2) (3))]

def grhs (j : Fin 18) (b : F) : F := if j = 17 then b else 0

def sval (t : Fin 3 → Fin 4 → F) (a : Fin 21 → F) : Slot → F :=
  Sum.elim (fun p => t p.1 p.2) a

def geqv (t : Fin 3 → Fin 4 → F) (a : Fin 21 → F) (b : F) (j : Fin 18) : F :=
  (∑ i : Fin 3, sval t a (gvar j i)) + grhs j b

def gcost (t : Fin 3 → Fin 4 → F) (a : Fin 21 → F) (b : F) : ℕ :=
  (Finset.univ.filter (fun j => geqv t a b j ≠ 0)).card

theorem gvar_inj (j : Fin 18) : Function.Injective (gvar j) := by
  revert j; decide

/-- multiplicities: target slots occur once, auxiliary slots twice -/
theorem gvar_count (s : Slot) :
    (Finset.univ.filter (fun p : Fin 18 × Fin 3 => gvar p.1 p.2 = s)).card =
      (match s with | Sum.inl _ => 1 | Sum.inr _ => 2) := by
  revert s; decide

theorem F_add_self (x : F) : x + x = 0 := by revert x; decide

theorem F_two : (2 : F) = 0 := by decide

theorem F_four : (4 : F) = 0 := by decide

theorem F_add_self_left (x y : F) : x + (x + y) = y := by revert x y; decide

theorem gad_sum (t : Fin 3 → Fin 4 → F) (a : Fin 21 → F) (b : F) :
    ∑ j, geqv t a b j = (∑ i, ∑ r, t i r) + b := by
  have hr : ∑ j : Fin 18, grhs j b = b := by simp [grhs]
  have hs : ∑ j : Fin 18, ∑ i : Fin 3, sval t a (gvar j i) = ∑ i, ∑ r, t i r := by
    rw [← Fintype.sum_prod_type' (f := fun j i => sval t a (gvar j i))]
    rw [← Finset.sum_fiberwise (Finset.univ) (fun p : Fin 18 × Fin 3 => gvar p.1 p.2)
      (fun p => sval t a (gvar p.1 p.2))]
    have : ∀ s : Slot, ∑ p ∈ Finset.univ.filter (fun p : Fin 18 × Fin 3 => gvar p.1 p.2 = s),
        sval t a (gvar p.1 p.2) = (match s with | Sum.inl _ => 1 | Sum.inr _ => 2 : ℕ) • sval t a s := by
      intro s
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
        gvar_count]
    rw [Fintype.sum_congr _ _ this, Fintype.sum_sum_type]
    simp only [one_smul, two_nsmul, F_add_self, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]; rfl
  unfold geqv; rw [Finset.sum_add_distrib, hs, hr]

theorem gwit_eqv_0 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 0 = 0 := by
  have e : geqv t (gwit t b) b 0 = (t (0) (0)) + ((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2)))) + (((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_1 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 1 = 0 := by
  have e : geqv t (gwit t b) b 1 = (t (0) (1)) + ((0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3)))) + (((0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3))) + t (0) (1))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_2 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 2 = 0 := by
  have e : geqv t (gwit t b) b 2 = (t (0) (2)) + ((b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3)))) + (((b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3))) + t (0) (2))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_3 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 3 = 0 := by
  have e : geqv t (gwit t b) b 3 = (t (0) (3)) + ((0)) + (((0) + t (0) (3))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_4 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 4 = 0 := by
  have e : geqv t (gwit t b) b 4 = (t (1) (0)) + ((0)) + (((0) + t (1) (0))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_5 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 5 = 0 := by
  have e : geqv t (gwit t b) b 5 = (t (1) (1)) + ((0)) + (((0) + t (1) (1))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_6 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 6 = 0 := by
  have e : geqv t (gwit t b) b 6 = (t (1) (2)) + ((0)) + (((0) + t (1) (2))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_7 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 7 = 0 := by
  have e : geqv t (gwit t b) b 7 = (t (1) (3)) + ((0)) + (((0) + t (1) (3))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_8 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 8 = 0 := by
  have e : geqv t (gwit t b) b 8 = (t (2) (0)) + ((0)) + (((0) + t (2) (0))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_9 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 9 = 0 := by
  have e : geqv t (gwit t b) b 9 = (t (2) (1)) + (((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0))) + ((((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0)) + t (2) (1))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_10 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 10 = 0 := by
  have e : geqv t (gwit t b) b 10 = (t (2) (2)) + (((0) + t (1) (0))) + ((((0) + t (1) (0)) + t (2) (2))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_11 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 11 = 0 := by
  have e : geqv t (gwit t b) b 11 = (t (2) (3)) + (((0) + t (2) (0))) + ((((0) + t (2) (0)) + t (2) (3))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_12 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 12 = (∑ i, ∑ r, t i r) + b := by
  have e : geqv t (gwit t b) b 12 = ((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2)))) + ((0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3)))) + ((b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3)))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_13 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 13 = 0 := by
  have e : geqv t (gwit t b) b 13 = ((0)) + ((0)) + ((0)) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_14 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 14 = 0 := by
  have e : geqv t (gwit t b) b 14 = ((0)) + ((0)) + ((0)) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_15 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 15 = 0 := by
  have e : geqv t (gwit t b) b 15 = ((((0 + (t (0) (0) + t (2) (1)) + (t (0) (3)) + (t (1) (2))) + t (0) (0)) + t (2) (1))) + (((0) + t (0) (3))) + (((0) + t (1) (2))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_16 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 16 = 0 := by
  have e : geqv t (gwit t b) b 16 = (((0 + (t (0) (1)) + (t (1) (0) + t (2) (2)) + (t (1) (3))) + t (0) (1))) + ((((0) + t (1) (0)) + t (2) (2))) + (((0) + t (1) (3))) + 0 := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv_17 (t : Fin 3 → Fin 4 → F) (b : F) : geqv t (gwit t b) b 17 = 0 := by
  have e : geqv t (gwit t b) b 17 = (((b + (t (0) (2)) + (t (1) (1)) + (t (2) (0) + t (2) (3))) + t (0) (2))) + (((0) + t (1) (1))) + ((((0) + t (2) (0)) + t (2) (3))) + b := by
    simp only [geqv, Fin.sum_univ_three]; rfl
  rw [e]; ring_nf <;> simp only [F_two, F_four, mul_zero, zero_mul, add_zero, zero_add]

theorem gwit_eqv (t : Fin 3 → Fin 4 → F) (b : F) (j : Fin 18) :
    geqv t (gwit t b) b j = if j = 12 then (∑ i, ∑ r, t i r) + b else 0 := by
  fin_cases j
  · exact (gwit_eqv_0 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_1 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_2 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_3 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_4 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_5 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_6 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_7 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_8 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_9 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_10 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_11 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_12 t b).trans (if_pos rfl).symm
  · exact (gwit_eqv_13 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_14 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_15 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_16 t b).trans (if_neg (by decide)).symm
  · exact (gwit_eqv_17 t b).trans (if_neg (by decide)).symm

theorem gad_local (t : Fin 3 → Fin 4 → F) (b : F) :
    (∀ a, (if (∑ i, ∑ r, t i r) + b ≠ 0 then 1 else 0) ≤ gcost t a b) ∧
      gcost t (gwit t b) b = if (∑ i, ∑ r, t i r) + b ≠ 0 then 1 else 0 := by
  constructor
  · intro a
    split_ifs with h
    · rw [← gad_sum t a b] at h
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    · exact Nat.zero_le _
  · unfold gcost
    simp_rw [gwit_eqv]
    split_ifs with h
    · rw [Finset.card_eq_one]; refine ⟨12, ?_⟩
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj; by_contra hne; exact hj (if_neg hne)
      · rintro rfl; simpa using h
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; split_ifs with hj
      · push Not at h; simpa using h
      · simp

/-! ### the global gadget system -/

variable {ν ε : Type} [Fintype ν] [DecidableEq ν] [Fintype ε] [DecidableEq ε]

/-- slot `s` of the gadget of equation `e` as a variable of the gadget system -/
def slotMap (S : E3 ν ε) (e : ε) : Slot → (ν × Fin 4) ⊕ (ε × Fin 21) :=
  Sum.elim (fun p => Sum.inl (S.var e p.1, p.2)) (fun k => Sum.inr (e, k))

theorem slotMap_inj (S : E3 ν ε) (e : ε) : Function.Injective (slotMap S e) := by
  intro s s' h
  rcases s with ⟨i, r⟩ | k <;> rcases s' with ⟨i', r'⟩ | k' <;> simp [slotMap] at h
  · obtain ⟨h1, h2⟩ := h
    rw [S.inj e h1, h2]
  · rw [h]

/-- **The gadget system** of an E3 system: four copies of every variable, a Peres–Mermin gadget per equation. -/
def gadSys (S : E3 ν ε) : E3 ((ν × Fin 4) ⊕ (ε × Fin 21)) (ε × Fin 18) where
  var p i := slotMap S p.1 (gvar p.2 i)
  inj p := (slotMap_inj S p.1).comp (gvar_inj p.2)
  rhs p := grhs p.2 (S.rhs p.1)

/-- target values of the gadget of `e` under an assignment `y` -/
def tE (S : E3 ν ε) (y : (ν × Fin 4) ⊕ (ε × Fin 21) → F) (e : ε) : Fin 3 → Fin 4 → F :=
  fun i r => y (Sum.inl (S.var e i, r))

def aE (y : (ν × Fin 4) ⊕ (ε × Fin 21) → F) (e : ε) : Fin 21 → F := fun k => y (Sum.inr (e, k))

theorem y_slotMap (S : E3 ν ε) (y : (ν × Fin 4) ⊕ (ε × Fin 21) → F) (e : ε) (s : Slot) :
    y (slotMap S e s) = sval (tE S y e) (aE y e) s := by
  rcases s with ⟨i, r⟩ | k <;> rfl

theorem gad_viol (S : E3 ν ε) (y : (ν × Fin 4) ⊕ (ε × Fin 21) → F) :
    (gadSys S).toSys.viol y = ∑ e, gcost (tE S y e) (aE y e) (S.rhs e) := by
  unfold GSys.viol gcost
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_three]
  simp only [gadSys, geqv, Fin.sum_univ_three, y_slotMap, E3.toSys]

theorem E3_viol (S : E3 ν ε) (x : ν → F) :
    S.toSys.viol x = ∑ e, if x (S.var e 0) + x (S.var e 1) + x (S.var e 2) + S.rhs e ≠ 0 then 1 else 0 := by
  unfold GSys.viol
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_three]; rfl

/-- **The gadget system has the same optimum as the original E3 system** (no additive constant). -/
theorem gad_opt (S : E3 ν ε) : (gadSys S).toSys.opt = S.toSys.opt := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := S.toSys.exists_opt
    let t : ε → Fin 3 → Fin 4 → F := fun e i r => if r = 0 then x (S.var e i) else 0
    let y : (ν × Fin 4) ⊕ (ε × Fin 21) → F :=
      Sum.elim (fun p => if p.2 = 0 then x p.1 else 0) (fun q => gwit (t q.1) (S.rhs q.1) q.2)
    refine le_trans ((gadSys S).toSys.opt_le y) (le_of_eq ?_)
    rw [gad_viol, ← hx, E3_viol]
    refine Finset.sum_congr rfl fun e _ => ?_
    have htE : tE S y e = t e := by funext i r; simp [tE, y, t]
    have haE : aE y e = gwit (t e) (S.rhs e) := by funext k; simp [aE, y]
    rw [htE, haE, (gad_local (t e) (S.rhs e)).2]
    have hs : ∑ i, ∑ r, t e i r = x (S.var e 0) + x (S.var e 1) + x (S.var e 2) := by
      simp [t, Fin.sum_univ_three, Fin.sum_univ_four]
    rw [hs]
  · obtain ⟨y, hy⟩ := (gadSys S).toSys.exists_opt
    let x : ν → F := fun v => ∑ r, y (Sum.inl (v, r))
    refine le_trans (S.toSys.opt_le x) ?_
    rw [← hy, gad_viol, E3_viol]
    refine Finset.sum_le_sum fun e _ => ?_
    have h := (gad_local (tE S y e) (S.rhs e)).1 (aE y e)
    have hs : ∑ i, ∑ r, tE S y e i r = x (S.var e 0) + x (S.var e 1) + x (S.var e 2) := by
      simp [tE, x, Fin.sum_univ_three]
    rw [hs] at h; exact h

end PauliCtx.Hardness
