/-
Werner.lean — loose end of item 4 (R35): the Werner-pair winning probability of the W(2n−1,2) line–point game,
derived in Lean from the actual measurements (Bodor–Homa–Naszvadi–Koniorczyk, arXiv 2612.12092, Prop. 2).

Model. n Werner pairs of fidelity F, written in the Bell basis (this is the definition of a Werner pair:
ρ_F = F |Φ⁺⟩⟨Φ⁺| + (1 − F)/3 Σ_{σ = X,Y,Z} (σ ⊗ 1)|Φ⁺⟩⟨Φ⁺|(σ ⊗ 1)): the shared state is the mixture of
(P_c ⊗ 1)|Φ⟩ over c ∈ F₂^{2n}, with weight Π_i (F if c_i = 0 else (1 − F)/3). Alice measures the three commuting
Paulis of her line, Bob the transpose of his point (`QuantumGame.lean`). The referee asks a uniform ordered line
(a, b) and a uniform point of it.
  * `conj_projP`, `conj_projA` : twisting by P_c flips the outcome of P_x by ω(x, c).
  * `twisted_win`              : with (P_c ⊗ 1)|Φ⟩ the question (a, b; k) is won iff ω(x_k, c) = 0.
  * `werner_corr`              : Σ_c w(c)[ω(x, c) = 0] = (1 + η^{wt x})/2, η = (4F − 1)/3.
  * `sum_eta_wt`               : Σ_{x ∈ F₂^{2n}} η^{wt x} = (1 + 3η)^n.
  * `werner_value`             : the winning probability equals SQ n F = 1/2 + ((4F)ⁿ − 1)/(2(4ⁿ − 1)).
-/
import PauliContextuality.QuantumGame
import PauliContextuality.Noise
import PauliContextuality.SectionQSecGen
import PauliContextuality.Rates

open Matrix Complex Finset
open scoped Kronecker

namespace PauliCtx.Spectral

variable {N : ℕ}

/-! ### the twisted EPR states -/

/-- (P_c ⊗ 1)|Φ⟩ -/
noncomputable def eprC (c : V N) : Bas N × Bas N → ℂ := (P c ⊗ₖ (1 : Matrix (Bas N) (Bas N) ℂ)) *ᵥ epr N

theorem eprC_expect (c : V N) (A B : Matrix (Bas N) (Bas N) ℂ) :
    star (eprC c) ⬝ᵥ ((A ⊗ₖ Bᵀ) *ᵥ eprC c) = (P c * A * P c * B).trace / 2 ^ N := by
  unfold eprC
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.conjTranspose_kronecker, (pauli_hermitian c).eq, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, epr_expect]

theorem pm_real_cast (t : F) : ((pm t : ℤ) : ℂ) = if t = 0 then 1 else -1 := by
  unfold pm; split_ifs <;> simp

theorem conj_P (c x : V N) : P c * P x * P c = ((pm (omega x c) : ℤ) : ℂ) • P x := by
  rw [pauli_comm x c, smul_mul_assoc, Matrix.mul_assoc, pauli_sq, Matrix.mul_one, iPow_dbl, pm_real_cast]

theorem conj_projP (c x : V N) (u : F) : P c * projP x u * P c = projP x (u + omega x c) := by
  unfold projP
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, pauli_sq,
    Matrix.mul_smul, Matrix.smul_mul, conj_P, smul_smul, pm_add]
  push_cast; ring_nf

theorem conj3 (Q X Y Z : Matrix (Bas N) (Bas N) ℂ) (h : Q * Q = 1) :
    Q * (X * Y * Z) * Q = (Q * X * Q) * (Q * Y * Q) * (Q * Z * Q) := by
  have e : (Q * X * Q) * (Q * Y * Q) * (Q * Z * Q) = Q * X * (Q * Q) * Y * (Q * Q) * Z * Q := by
    simp only [Matrix.mul_assoc]
  rw [e, h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- the shift of Alice's three outcomes caused by the twist P_c -/
def shiftC (a b c : V N) : F × F × F := (omega a c, omega b c, omega (a + b) c)

theorem conj_projA (a b c : V N) (o : F × F × F) :
    P c * projA a b o * P c = projA a b (o + shiftC a b c) := by
  unfold projA
  rw [conj3 _ _ _ _ (pauli_sq c), conj_projP, conj_projP, conj_projP]; rfl

theorem projP_orth (x : V N) (u : F) : projP x u * projP x (u + 1) = 0 := by
  have hP := pauli_sq x
  unfold projP
  rcases F_cases01 u with rfl | rfl
  · simp only [zero_add, pm_zero', pm_one', Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, hP]
    module
  · have : (1 : F) + 1 = 0 := by decide
    simp only [this, pm_zero', pm_one', Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, hP]
    module

theorem oc_add (o s : F × F × F) (k : Fin 3) : oc (o + s) k = oc o k + oc s k := by
  fin_cases k <;> rfl

theorem oc_shift (a b c : V N) (k : Fin 3) : oc (shiftC a b c) k = omega (pt3 a b k) c := by
  fin_cases k <;> rfl

/-- **twisted win**: with the shared state (P_c ⊗ 1)|Φ⟩ the question (a, b; k) is won iff ω(x_k, c) = 0 -/
theorem twisted_win {a b : V N} (h : omega a b = 0) (c : V N) (k : Fin 3) :
    ∑ o : F × F × F, star (eprC c) ⬝ᵥ ((projA a b o ⊗ₖ (projP (pt3 a b k) (oc o k))ᵀ) *ᵥ eprC c) =
      if omega (pt3 a b k) c = 0 then 1 else 0 := by
  simp_rw [eprC_expect, conj_projA]
  rw [← Finset.sum_div]
  -- reindex o ↦ o + s
  have hre := Equiv.sum_comp (Equiv.addRight (shiftC a b c))
    (fun o => (projA a b o * projP (pt3 a b k) (oc (o + shiftC a b c) k)).trace)
  have hss : shiftC a b c + shiftC a b c = 0 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> exact add_self_F _
  simp only [Equiv.coe_addRight, add_assoc, hss, add_zero] at hre
  rw [hre]
  simp_rw [oc_add, oc_shift]
  by_cases hk : omega (pt3 a b k) c = 0
  · simp only [hk, add_zero, projA_absorb h, if_true]
    rw [← trace_sum, projA_sum, trace_one, card_bas]
    exact div_self (pow_ne_zero _ two_ne_zero)
  · have h1 : omega (pt3 a b k) c = 1 := by
      generalize omega (pt3 a b k) c = t at hk ⊢; revert t; decide
    simp only [h1, if_neg one_ne_zero]
    rw [div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [← projA_absorb h o k, Matrix.mul_assoc, projP_orth, Matrix.mul_zero, trace_zero]

/-! ### Werner weights -/

/-- weight of the Bell-basis twist c for n Werner pairs of fidelity F -/
noncomputable def wW (Fid : ℝ) (c : V N) : ℝ := ∏ i, if c.1 i = 0 ∧ c.2 i = 0 then Fid else (1 - Fid) / 3

/-- number of qubits on which x acts nontrivially -/
def wt (x : V N) : ℕ := (univ.filter (fun i => ¬ (x.1 i = 0 ∧ x.2 i = 0))).card

/-- V N as functions to single-qubit labels -/
def vEquiv (N : ℕ) : (Fin N → F × F) ≃ V N := Equiv.arrowProdEquivProdArrow _ _ _

theorem sum_V_prod (f : Fin N → F × F → ℝ) :
    ∑ c : V N, ∏ i, f i (c.1 i, c.2 i) = ∏ i, ∑ t : F × F, f i t := by
  rw [Finset.prod_univ_sum, ← Fintype.sum_equiv (vEquiv N) (fun d => ∏ i, f i (d i))]
  · simp [Fintype.piFinset_univ]
  · intro d; rfl

theorem pm_omega_prod (x c : V N) :
    ((pm (omega x c) : ℤ) : ℝ) = ∏ i, ((pm (x.1 i * c.2 i + x.2 i * c.1 i) : ℤ) : ℝ) := by
  unfold omega
  induction (univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [pm]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, pm_add]; push_cast; rw [ih]

theorem two_F : (2 : F) = 0 := by decide
theorem one_add_one_F : (1 : F) + 1 = 0 := by decide

/-- one qubit: Σ_t w(t) (−1)^{ω(x_i, t)} -/
theorem qubit_corr (Fid : ℝ) (x : F × F) :
    ∑ t : F × F, (if t.1 = 0 ∧ t.2 = 0 then Fid else (1 - Fid) / 3) * ((pm (x.1 * t.2 + x.2 * t.1) : ℤ) : ℝ) =
      if x.1 = 0 ∧ x.2 = 0 then 1 else (4 * Fid - 1) / 3 := by
  rw [Fintype.sum_prod_type]
  rw [show (univ : Finset F) = {0, 1} by decide]
  obtain ⟨x1, x2⟩ := x
  rcases F_cases01 x1 with rfl | rfl <;> rcases F_cases01 x2 with rfl | rfl <;>
    simp [pm, two_F, one_add_one_F] <;> ring

theorem qubit_weight (Fid : ℝ) :
    ∑ t : F × F, (if t.1 = 0 ∧ t.2 = 0 then Fid else (1 - Fid) / 3) = 1 := by
  rw [Fintype.sum_prod_type, show (univ : Finset F) = {0, 1} by decide]
  simp; ring

theorem sum_wW (Fid : ℝ) : ∑ c : V N, wW Fid c = 1 := by
  unfold wW
  rw [sum_V_prod (fun _ t => if t.1 = 0 ∧ t.2 = 0 then Fid else (1 - Fid) / 3)]
  simp [qubit_weight]

theorem prod_ite_wt (x : V N) (η : ℝ) :
    ∏ i, (if x.1 i = 0 ∧ x.2 i = 0 then 1 else η) = η ^ wt x := by
  rw [Finset.prod_ite]; simp [wt]

/-- **Werner correlation**: Σ_c w(c)[ω(x, c) = 0] = (1 + η^{wt x})/2 -/
theorem werner_corr (Fid : ℝ) (x : V N) :
    ∑ c : V N, wW Fid c * (if omega x c = 0 then 1 else 0) = (1 + ((4 * Fid - 1) / 3) ^ wt x) / 2 := by
  have hind : ∀ c : V N, (if omega x c = 0 then (1 : ℝ) else 0) = (1 + ((pm (omega x c) : ℤ) : ℝ)) / 2 := by
    intro c; unfold pm; split_ifs <;> norm_num
  have hsplit : ∀ c : V N, wW Fid c * (if omega x c = 0 then (1 : ℝ) else 0) =
      (wW Fid c + wW Fid c * ((pm (omega x c) : ℤ) : ℝ)) / 2 := by
    intro c; rw [hind]; ring
  simp_rw [hsplit]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_wW]
  congr 2
  simp_rw [pm_omega_prod, wW, ← Finset.prod_mul_distrib]
  rw [sum_V_prod (fun i t => (if t.1 = 0 ∧ t.2 = 0 then Fid else (1 - Fid) / 3) *
    ((pm (x.1 i * t.2 + x.2 i * t.1) : ℤ) : ℝ))]
  exact (Finset.prod_congr rfl fun i _ => qubit_corr Fid (x.1 i, x.2 i)).trans (prod_ite_wt x _)

/-- Σ_x η^{wt x} = (1 + 3η)^n -/
theorem sum_eta_wt (η : ℝ) : ∑ x : V N, η ^ wt x = (1 + 3 * η) ^ N := by
  simp_rw [← prod_ite_wt]
  rw [sum_V_prod (fun _ t => if t.1 = 0 ∧ t.2 = 0 then 1 else η)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_prod_type, show (univ : Finset F) = {0, 1} by decide]
  simp; ring

/-! ### the game -/

/-- winning probability of question (a, b; k) with n Werner pairs, from the measurements -/
noncomputable def wernerQ (Fid : ℝ) (a b : V N) (k : Fin 3) : ℂ :=
  ∑ c : V N, (wW Fid c : ℂ) *
    ∑ o : F × F × F, star (eprC c) ⬝ᵥ ((projA a b o ⊗ₖ (projP (pt3 a b k) (oc o k))ᵀ) *ᵥ eprC c)

theorem wernerQ_eq (Fid : ℝ) {a b : V N} (h : omega a b = 0) (k : Fin 3) :
    wernerQ Fid a b k = (((1 + ((4 * Fid - 1) / 3) ^ wt (pt3 a b k)) / 2 : ℝ) : ℂ) := by
  unfold wernerQ
  simp_rw [twisted_win h]
  rw [← werner_corr]; push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- the value of the line–point game of W(2n−1,2): a uniform ordered line (a, b) and a uniform point of it -/
noncomputable def wernerValue (N : ℕ) (Fid : ℝ) : ℂ :=
  (∑ p ∈ OP (Wpts N), ∑ k : Fin 3, wernerQ Fid p.1 p.2 k) / (3 * (OP (Wpts N)).card)

theorem card_perp {x : V N} (hx : x ≠ 0) :
    2 * ((univ.filter (fun b : V N => omega x b = 0)).card : ℤ) = 4 ^ N := by
  rw [SectionSquare.two_card_zero, Finset.sum_add_distrib, SectionSquare.orth0 hx, add_zero, SectionSquare.sum_one_V]

/-- every point lies in the same number of ordered lines as first point -/
theorem card_fst {x : V N} (hx : x ∈ Wpts N) :
    2 * (((OP (Wpts N)).filter (fun p => p.1 = x)).card : ℤ) = 4 ^ N - 4 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact zero_not_mem_W N hx
  have hset : (OP (Wpts N)).filter (fun p => p.1 = x) =
      ((univ.filter (fun b : V N => omega x b = 0)) \ {0, x}).image (fun b => (x, b)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_OP, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Wpts, Finset.mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨⟨ha, hb, hω, hab⟩, rfl⟩
      refine ⟨b, ⟨hω, ?_⟩, rfl, rfl⟩
      rintro (h | h)
      · exact hb h
      · apply hab; rw [h]; exact add_self_V _
    · rintro ⟨b', ⟨hω, hb'⟩, rfl, rfl⟩
      push Not at hb'
      refine ⟨⟨hx0, hb'.1, hω, ?_⟩, rfl⟩
      intro h; apply hb'.2
      calc b' = x + (x + b') := by rw [← add_assoc, add_self_V, zero_add]
        _ = x := by rw [h, add_zero]
  rw [hset, Finset.card_image_of_injective _ (fun b b' h => by simpa using h)]
  have hsub : ({0, x} : Finset (V N)) ⊆ univ.filter (fun b : V N => omega x b = 0) := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · simp [omega]
    · simp [omega_self]
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair (Ne.symm hx0)]
  have := card_perp hx0
  have hle : 2 ≤ (univ.filter (fun b : V N => omega x b = 0)).card := by
    have := Finset.card_le_card hsub; rwa [Finset.card_pair (Ne.symm hx0)] at this
  push_cast [hle]; omega

theorem OP_swap {a b : V N} : (a, b) ∈ OP (Wpts N) ↔ (b, a) ∈ OP (Wpts N) := by
  simp only [mem_OP]; rw [omega_comm, add_comm]; tauto

theorem OP_shear {a b : V N} : (a, b) ∈ OP (Wpts N) ↔ (a, a + b) ∈ OP (Wpts N) := by
  simp only [mem_OP, Wpts, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
  rw [omega_add_right, omega_self, zero_add, ← add_assoc, add_self_V, zero_add]
  tauto

/-- Σ over ordered lines of a function of one of the three points = (4ⁿ/2 − 2) Σ over points -/
theorem sum_OP_pt (g : V N → ℝ) (k : Fin 3) :
    ∑ p ∈ OP (Wpts N), g (pt3 p.1 p.2 k) = ((4 : ℝ) ^ N / 2 - 2) * ∑ x ∈ Wpts N, g x := by
  -- reduce k = 1, 2 to k = 0
  have h0 : ∑ p ∈ OP (Wpts N), g p.1 = ((4 : ℝ) ^ N / 2 - 2) * ∑ x ∈ Wpts N, g x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Wpts N)
      (fun p hp => (mem_OP.1 hp).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
      nsmul_eq_mul]
    have := card_fst hx
    have h' : (((OP (Wpts N)).filter (fun p => p.1 = x)).card : ℝ) = (4 : ℝ) ^ N / 2 - 2 := by
      have : (2 : ℝ) * (((OP (Wpts N)).filter (fun p => p.1 = x)).card : ℝ) = 4 ^ N - 4 := by
        exact_mod_cast this
      linarith
    rw [h']
  have hswap : ∑ p ∈ OP (Wpts N), g p.2 = ∑ p ∈ OP (Wpts N), g p.1 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl)
      (fun p _ => rfl) (fun p _ => rfl)
    · exact OP_swap.1 hp
    · exact OP_swap.1 hp
  have hshear : ∑ p ∈ OP (Wpts N), g (p.1 + p.2) = ∑ p ∈ OP (Wpts N), g p.2 := by
    refine Finset.sum_nbij' (fun p => (p.1, p.1 + p.2)) (fun p => (p.1, p.1 + p.2)) (fun p hp => ?_)
      (fun p hp => ?_) (fun p _ => ?_) (fun p _ => ?_) (fun p _ => rfl)
    · exact OP_shear.1 hp
    · exact OP_shear.1 hp
    · simp [← add_assoc, add_self_V]
    · simp [← add_assoc, add_self_V]
  fin_cases k
  · exact h0
  · show ∑ p ∈ OP (Wpts N), g p.2 = _; rw [hswap, h0]
  · show ∑ p ∈ OP (Wpts N), g (p.1 + p.2) = _; rw [hshear, hswap, h0]

theorem card_OP_W' : ((OP (Wpts N)).card : ℝ) = ((4 : ℝ) ^ N / 2 - 2) * (4 ^ N - 1) := by
  have h := sum_OP_pt (N := N) (fun _ => 1) 0
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_Wpts] at h
  rw [h, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; push_cast; ring

theorem wt_zero : wt (0 : V N) = 0 := by simp [wt]

/-- **Werner value of the W(2n−1,2) game** (Bodor et al., Prop. 2), from the measurements: for n ≥ 2,
the winning probability with n Werner pairs of fidelity F is 1/2 + ((4F)ⁿ − 1)/(2(4ⁿ − 1)). -/
theorem werner_value (hN : 2 ≤ N) (Fid : ℝ) : wernerValue N Fid = (SQ N Fid : ℂ) := by
  set c : ℝ := (4 : ℝ) ^ N / 2 - 2 with hcdef
  set S : ℝ := ∑ x ∈ Wpts N, (1 + ((4 * Fid - 1) / 3) ^ wt x) / 2 with hSdef
  have hreal : ∑ p ∈ OP (Wpts N), ∑ k : Fin 3, (1 + ((4 * Fid - 1) / 3) ^ wt (pt3 p.1 p.2 k)) / 2 = 3 * (c * S) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => sum_OP_pt (fun x => (1 + ((4 * Fid - 1) / 3) ^ wt x) / 2) k]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hsum : ∑ p ∈ OP (Wpts N), ∑ k : Fin 3, wernerQ Fid p.1 p.2 k = ((3 * (c * S) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl
      (fun k _ => wernerQ_eq Fid (mem_OP.1 hp).2.2.1 k)), ← hreal]
    push_cast; rfl
  have hW : S = ((4 : ℝ) ^ N - 1) / 2 + ((4 * Fid) ^ N - 1) / 2 := by
    have hall : ∑ x : V N, (1 + ((4 * Fid - 1) / 3) ^ wt x) / 2 = ((4 : ℝ) ^ N + (4 * Fid) ^ N) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, sum_eta_wt]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have : (Fintype.card (V N) : ℝ) = 4 ^ N := by
        simp [Fintype.card_prod, ZMod.card]; rw [← mul_pow]; norm_num
      rw [this]; congr 2; ring
    rw [hSdef, Wpts, Finset.sum_erase_eq_sub (Finset.mem_univ 0), hall, wt_zero]; ring
  have h4 : (16 : ℝ) ≤ 4 ^ N := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hc : c ≠ 0 := by rw [hcdef]; linarith
  have hd : ((4 : ℝ) ^ N - 1) ≠ 0 := by linarith
  have hcard : ((OP (Wpts N)).card : ℂ) = ((c * (4 ^ N - 1) : ℝ) : ℂ) := by
    rw [← card_OP_W']; push_cast; rfl
  unfold wernerValue
  rw [hsum, hcard, show (3 : ℂ) * ((c * (4 ^ N - 1) : ℝ) : ℂ) = ((3 * (c * (4 ^ N - 1)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_div]
  congr 1
  rw [hW]; unfold SQ
  field_simp

end PauliCtx.Spectral
