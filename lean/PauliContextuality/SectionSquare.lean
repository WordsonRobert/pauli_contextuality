/-
SectionSquare.lean — the section–square law and the completion bound for Q⁻(2N+1,2).

Labels on N+1 qubits are split as p = (x₀, z₀; w) with w a label on N qubits.
  H ∩ Q⁻ = { hv v = (0, q₊(v); v) : v ≠ 0 }      (a copy of W(2N−1,2))
  outside = { ov w z = (1, z; w) : q₊(w) = 1 }
-/
import PauliContextuality.SpectralConfig
import PauliContextuality.AntisymSpectral

open Matrix Complex

namespace PauliCtx.SectionSquare

open Spectral

variable {N : ℕ}

/-! ### splitting labels -/

/-- the label `(x₀, z₀; w)` on `N+1` qubits -/
def mk (x0 z0 : F) (w : V N) : V (N + 1) := (Fin.cons x0 w.1, Fin.cons z0 w.2)

/-- the tail of a label -/
def tl (p : V (N + 1)) : V N := (Fin.tail p.1, Fin.tail p.2)

theorem mk_eta (p : V (N + 1)) : mk (p.1 0) (p.2 0) (tl p) = p := by
  simp [mk, tl, Fin.cons_self_tail]

@[simp] theorem mk_fst0 (x0 z0 : F) (w : V N) : (mk x0 z0 w).1 0 = x0 := rfl
@[simp] theorem mk_snd0 (x0 z0 : F) (w : V N) : (mk x0 z0 w).2 0 = z0 := rfl
@[simp] theorem tl_mk (x0 z0 : F) (w : V N) : tl (mk x0 z0 w) = w := by
  simp [mk, tl]

theorem mk_inj {x0 z0 x0' z0' : F} {w w' : V N} :
    mk x0 z0 w = mk x0' z0' w' ↔ x0 = x0' ∧ z0 = z0' ∧ w = w' := by
  constructor
  · intro h
    refine ⟨congrArg (fun p => p.1 0) h, congrArg (fun p => p.2 0) h, ?_⟩
    have := congrArg tl h; simpa using this
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem mk_add (x0 z0 x0' z0' : F) (w w' : V N) :
    mk x0 z0 w + mk x0' z0' w' = mk (x0 + x0') (z0 + z0') (w + w') := by
  refine Prod.ext ?_ ?_ <;> (funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [mk])

theorem mk_zero : mk (0 : F) 0 (0 : V N) = 0 := by
  refine Prod.ext ?_ ?_ <;> (funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [mk])

theorem mk_eq_zero {x0 z0 : F} {w : V N} : mk x0 z0 w = 0 ↔ x0 = 0 ∧ z0 = 0 ∧ w = 0 := by
  rw [← mk_zero, mk_inj]

theorem omega_mk (x0 z0 x0' z0' : F) (w w' : V N) :
    omega (mk x0 z0 w) (mk x0' z0' w') = x0 * z0' + z0 * x0' + omega w w' := by
  simp [omega, mk, Fin.sum_univ_succ]

theorem qplus_mk (x0 z0 : F) (w : V N) : qplus (mk x0 z0 w) = x0 * z0 + qplus w := by
  simp [qplus, mk, Fin.sum_univ_succ]

theorem qminus_mk (x0 z0 : F) (w : V N) :
    qminus (mk x0 z0 w) = x0 * z0 + x0 + z0 + qplus w := by
  rw [qminus, qplus_mk, mk_fst0, mk_snd0]; ring

/-- one-qubit Y-count as an element of ZMod 4 -/
def yc (x z : F) : ZMod 4 := if x = 1 ∧ z = 1 then 1 else 0

theorem ycount_mk (x0 z0 : F) (w : V N) :
    ((ycount (mk x0 z0 w) : ℕ) : ZMod 4) = yc x0 z0 + ycount w := by
  simp only [ycount, Finset.card_filter, Fin.sum_univ_succ, mk, Fin.cons_zero, Fin.cons_succ]
  push_cast
  simp only [yc]

theorem dot_cons (a b : F) (u v : Fin N → F) :
    dot (Fin.cons a u : Fin (N + 1) → F) (Fin.cons b v) = a * b + dot u v := by
  simp [dot, Fin.sum_univ_succ]

/-- one-qubit phase -/
def ph1 (x z x' z' : F) : ZMod 4 := yc x z + yc x' z' + dbl (z * x') - yc (x + x') (z + z')

theorem ph_mk (x0 z0 x0' z0' : F) (w w' : V N) :
    ph (mk x0 z0 w) (mk x0' z0' w') = ph1 x0 z0 x0' z0' + ph w w' := by
  unfold ph
  rw [mk_add, ycount_mk, ycount_mk, ycount_mk]
  simp only [mk, dot_cons, dbl_add]
  unfold ph1
  ring


/-! ### the two families of points -/

/-- points of `H ∩ Q⁻`: `hv v = (0, q₊(v); v)` -/
def hv (v : V N) : V (N + 1) := mk 0 (qplus v) v

/-- outside points: `ov w z = (1, z; w)` -/
def ov (w : V N) (z : F) : V (N + 1) := mk 1 z w

variable (N) in
/-- the elliptic quadric on `N+1` qubits -/
def QMs : Finset (V (N + 1)) := Finset.univ.filter (fun p => p ≠ 0 ∧ qminus p = 0)

variable (N) in
def HQs : Finset (V (N + 1)) := (QMs N).filter (fun p => p.1 0 = 0)

variable (N) in
def Os : Finset (V (N + 1)) := (QMs N).filter (fun p => ¬ p.1 0 = 0)

variable (N) in
def Wn : Finset (V N) := Finset.univ.erase 0

variable (N) in
def Bs : Finset (V N) := Finset.univ.filter (fun w => qplus w = 1)

theorem F_ne_zero {x : F} (h : ¬ x = 0) : x = 1 := by revert x h; decide

theorem F_add_eq_zero {x y : F} : x + y = 0 ↔ x = y := by revert x y; decide
theorem F_add_self (x : F) : x + x = 0 := by revert x; decide

theorem mem_HQs_mk (c : F) (u : V N) : mk 0 c u ∈ HQs N ↔ c = qplus u ∧ u ≠ 0 := by
  rw [HQs, Finset.mem_filter, QMs, Finset.mem_filter, qminus_mk, ne_eq, mk_eq_zero]
  simp only [zero_mul, zero_add, Finset.mem_univ, true_and, mk_fst0, and_true]
  rw [F_add_eq_zero]
  constructor
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, fun hu => hne ⟨by rw [hu]; simp [qplus], hu⟩⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨fun h => hu h.2, rfl⟩

theorem hv_mem {v : V N} : hv v ∈ HQs N ↔ v ∈ Wn N := by
  rw [hv, mem_HQs_mk]; simp [Wn]

theorem mem_Os_mk (z : F) (w : V N) : mk 1 z w ∈ Os N ↔ qplus w = 1 := by
  rw [Os, Finset.mem_filter, QMs, Finset.mem_filter, qminus_mk, ne_eq, mk_eq_zero]
  simp only [Finset.mem_univ, true_and, mk_fst0]
  have e : (1 : F) * z + 1 + z + qplus w = 1 + qplus w := by
    linear_combination F_add_self z
  rw [e, F_add_eq_zero]
  have h10 : ¬ (1 : F) = 0 := by decide
  constructor
  · rintro ⟨⟨-, h⟩, -⟩; exact h.symm
  · intro h; exact ⟨⟨fun h' => h10 h'.1, h.symm⟩, h10⟩

theorem ov_mem {w : V N} {z : F} : ov w z ∈ Os N ↔ w ∈ Bs N := by
  rw [ov, mem_Os_mk]; simp [Bs]

theorem HQs_eta {p : V (N + 1)} (hp : p ∈ HQs N) : hv (tl p) = p ∧ tl p ∈ Wn N := by
  have h0 : p.1 0 = 0 := (Finset.mem_filter.1 hp).2
  rw [← mk_eta p, h0, mem_HQs_mk] at hp
  refine ⟨?_, by simpa [Wn] using hp.2⟩
  conv_rhs => rw [← mk_eta p]
  rw [hv, h0, hp.1]

theorem Os_eta {p : V (N + 1)} (hp : p ∈ Os N) : ov (tl p) (p.2 0) = p ∧ tl p ∈ Bs N := by
  have h0 : p.1 0 = 1 := F_ne_zero (Finset.mem_filter.1 hp).2
  rw [← mk_eta p, h0, mem_Os_mk] at hp
  refine ⟨?_, by simpa [Bs] using hp⟩
  conv_rhs => rw [← mk_eta p]
  rw [ov, h0]

theorem sum_HQs {β : Type*} [AddCommMonoid β] (f : V (N + 1) → β) :
    ∑ p ∈ HQs N, f p = ∑ v ∈ Wn N, f (hv v) := by
  symm
  refine Finset.sum_nbij' hv tl (fun v hv' => hv_mem.2 hv') (fun p hp => (HQs_eta hp).2)
    (fun v _ => by simp [hv]) (fun p hp => (HQs_eta hp).1) (fun _ _ => rfl)

theorem sum_Os {β : Type*} [AddCommMonoid β] (f : V (N + 1) → β) :
    ∑ p ∈ Os N, f p = ∑ w ∈ Bs N, ∑ z : F, f (ov w z) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => ov x.1 x.2) (fun p => (tl p, p.2 0))
    (fun x hx => ov_mem.2 (Finset.mem_product.1 hx).1)
    (fun p hp => Finset.mem_product.2 ⟨(Os_eta hp).2, Finset.mem_univ _⟩)
    (fun x _ => by simp [ov]) (fun p hp => (Os_eta hp).1) (fun _ _ => rfl)


/-! ### a general three-factor trace formula -/

/-- a complex-weighted sum of Paulis -/
noncomputable def Mc {n : ℕ} (X : Finset (V n)) (f : V n → ℂ) : Matrix (Bas n) (Bas n) ℂ :=
  ∑ a ∈ X, f a • P a

theorem trace_Mc3 {n : ℕ} (A B C : Finset (V n)) (f1 f2 f3 : V n → ℂ) :
    (Mc A f1 * Mc B f2 * Mc C f3).trace =
      2 ^ n * ∑ a ∈ A, ∑ b ∈ B, if a + b ∈ C then f1 a * f2 b * f3 (a + b) * iPow (ph a b) else 0 := by
  unfold Mc
  rw [Finset.sum_mul_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, trace_sum]
  simp_rw [smul_mul_smul_comm, trace_smul, trace_pauli_mul3, smul_eq_mul]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> ring

theorem Mg_eq_Mc {n : ℕ} (X : Finset (V n)) (g : V n → ℤ) : Mg X g = Mc X (fun a => (g a : ℂ)) := rfl

theorem trace_Mc3_zero {n : ℕ} (A B C : Finset (V n)) (f1 f2 f3 : V n → ℂ)
    (h : ∀ a ∈ A, ∀ b ∈ B, a + b ∉ C) : (Mc A f1 * Mc B f2 * Mc C f3).trace = 0 := by
  rw [trace_Mc3]
  rw [Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => if_neg (h a ha b hb), mul_zero]

theorem fst0_add (p q : V (N + 1)) : (p + q).1 0 = p.1 0 + q.1 0 := rfl

theorem HQs_fst {p : V (N + 1)} (hp : p ∈ HQs N) : p.1 0 = 0 := (Finset.mem_filter.1 hp).2
theorem Os_fst {p : V (N + 1)} (hp : p ∈ Os N) : p.1 0 = 1 := F_ne_zero (Finset.mem_filter.1 hp).2

theorem QMs_split (g : V (N + 1) → ℂ) : Mc (QMs N) g = Mc (HQs N) g + Mc (Os N) g := by
  unfold Mc HQs Os
  rw [Finset.sum_filter_add_sum_filter_not]

/-- **trace decomposition**: tr M³ = tr M_H³ + 3 tr(M_O M_O M_H). -/
theorem trace_cube_split (g : V (N + 1) → ℂ) :
    (Mc (QMs N) g * Mc (QMs N) g * Mc (QMs N) g).trace =
      (Mc (HQs N) g * Mc (HQs N) g * Mc (HQs N) g).trace +
        3 * (Mc (Os N) g * Mc (Os N) g * Mc (HQs N) g).trace := by
  rw [QMs_split]
  set A := Mc (HQs N) g
  set B := Mc (Os N) g
  have hAAB : (A * A * B).trace = 0 := trace_Mc3_zero _ _ _ _ _ _ fun a ha b hb hc => by
    have := Os_fst hc; rw [fst0_add, HQs_fst ha, HQs_fst hb] at this; exact absurd this (by decide)
  have hABA : (A * B * A).trace = 0 := trace_Mc3_zero _ _ _ _ _ _ fun a ha b hb hc => by
    have := HQs_fst hc; rw [fst0_add, HQs_fst ha, Os_fst hb] at this; exact absurd this (by decide)
  have hBAA : (B * A * A).trace = 0 := trace_Mc3_zero _ _ _ _ _ _ fun a ha b hb hc => by
    have := HQs_fst hc; rw [fst0_add, Os_fst ha, HQs_fst hb] at this; exact absurd this (by decide)
  have hBBB : (B * B * B).trace = 0 := trace_Mc3_zero _ _ _ _ _ _ fun a ha b hb hc => by
    have := Os_fst hc; rw [fst0_add, Os_fst ha, Os_fst hb] at this; exact absurd this (by decide)
  have hABB : (A * B * B).trace = (B * B * A).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
  have hBAB : (B * A * B).trace = (B * B * A).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  have hexp : (A + B) * (A + B) * (A + B) = A * A * A + A * A * B + A * B * A + A * B * B
      + B * A * A + B * A * B + B * B * A + B * B * B := by
    simp only [add_mul, mul_add]; abel
  rw [hexp]
  simp only [trace_add]
  rw [hAAB, hABA, hBAA, hBBB, hABB, hBAB]
  ring


/-! ### the in-hyperplane part is two copies of W(2N−1,2) -/

theorem omega_hv (u v : V N) : omega (hv u) (hv v) = omega u v := by
  simp [hv, omega_mk]

theorem hv_add {u v : V N} (h : omega u v = 0) : hv u + hv v = hv (u + v) := by
  rw [hv, hv, hv, mk_add, qplus_add, h, add_zero, add_zero]

theorem ph1_zero (z z' : F) : ph1 0 z 0 z' = 0 := by
  simp [ph1, yc]

theorem chi_hv (u v : V N) : chi (hv u) (hv v) = chi u v := by
  simp only [chi, hv, ph_mk, ph1_zero, zero_add]

/-- the restricted assignment on `W(2N−1,2)` -/
def gH (g : V (N + 1) → ℤ) : V N → ℤ := fun v => g (hv v)

theorem trace_H_cube (g : V (N + 1) → ℤ) :
    (Mg (HQs N) g * Mg (HQs N) g * Mg (HQs N) g).trace =
      2 * (Mg (Wn N) (gH g) * Mg (Wn N) (gH g) * Mg (Wn N) (gH g)).trace := by
  rw [trace_cube_comm, trace_cube_comm, sum_HQs, pow_succ]
  have : ∀ v ∈ Wn N, (∑ b ∈ HQs N, if omega (hv v) b = 0 ∧ hv v + b ∈ HQs N then
        ((chi (hv v) b * g (hv v) * g b * g (hv v + b) : ℤ) : ℂ) else 0) =
      ∑ u ∈ Wn N, if omega v u = 0 ∧ v + u ∈ Wn N then
        ((chi v u * gH g v * gH g u * gH g (v + u) : ℤ) : ℂ) else 0 := by
    intro v _
    rw [sum_HQs]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [omega_hv, chi_hv]
    by_cases h : omega v u = 0
    · rw [hv_add h]; simp only [hv_mem, gH]
    · simp [h]
  rw [Finset.sum_congr rfl this]
  ring


/-! ### the outside part is a quadratic form in an antisymmetric matrix -/

theorem sum_F {β : Type*} [AddCommMonoid β] (f : F → β) : ∑ z : F, f z = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem iPow_one' : iPow 1 = I := by
  show I ^ 1 = I
  exact pow_one I
theorem iPow_three : iPow 3 = -I := by
  show I ^ 3 = -I
  rw [pow_succ, I_sq]; ring

theorem iPow_ph1_add (z z' : F) (t : ZMod 4) : iPow (ph1 1 z 1 z' + t) = iPow (ph1 1 z 1 z') * iPow t :=
  iPow_add _ _

/-- the elementary identity behind the law, one pair `(w, w')` at a time. -/
theorem key_term (x y : F → ℝ) (G : ℝ) (t : ZMod 4) (o : F) (h : red t = o) :
    (∑ z : F, ∑ z' : F, if z + z' = o then
        ((x z : ℂ) * (y z' : ℂ) * (G : ℂ) * iPow (ph1 1 z 1 z' + t)) else 0).re =
      ((starRingEnd ℂ) ((x 0 : ℂ) + I * (x 1 : ℂ)) * ((y 0 : ℂ) + I * (y 1 : ℂ)) * (G : ℂ) * iPow t).re := by
  have p00 : ph1 1 0 1 0 = 0 := by decide
  have p11 : ph1 1 1 1 1 = 0 := by decide
  have p01 : ph1 1 0 1 1 = 1 := by decide
  have p10 : ph1 1 1 1 0 = 3 := by decide
  simp only [sum_F, iPow_ph1_add, p00, p11, p01, p10, iPow_zero, iPow_one', iPow_three]
  have hc : (t = 0 ∧ o = 0) ∨ (t = 2 ∧ o = 0) ∨ (t = 1 ∧ o = 1) ∨ (t = 3 ∧ o = 1) := by
    subst h; revert t; decide
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp (config := {decide := true}) only [iPow_zero, iPow_two, iPow_one', iPow_three, if_true, if_false,
    show (0 : F) + 0 = 0 from rfl, show (1 : F) + 1 = 0 from rfl,
    show (0 : F) + 1 = 1 from rfl, show (1 : F) + 0 = 1 from rfl] <;>
  simp [Complex.mul_re, Complex.mul_im] <;> ring


/-- the antisymmetric matrix of the outside assignment -/
noncomputable def zf (g : V (N + 1) → ℤ) (w : V N) : ℂ := (g (ov w 0) : ℂ) + I * (g (ov w 1) : ℂ)

noncomputable def Cm (g : V (N + 1) → ℤ) : Matrix (Bas N) (Bas N) ℂ := Mc (Bs N) (zf g)

theorem Mc_conjTranspose {n : ℕ} (X : Finset (V n)) (f : V n → ℂ) :
    (Mc X f)ᴴ = Mc X (fun a => (starRingEnd ℂ) (f a)) := by
  unfold Mc
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conjTranspose_smul, (pauli_hermitian a).eq]
  rfl

theorem re_two_pow_mul (k : ℕ) (z : ℂ) : ((2 : ℂ) ^ k * z).re = 2 ^ k * z.re := by
  rw [show (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]

theorem qplus_add_B {w w' : V N} (hw : w ∈ Bs N) (hw' : w' ∈ Bs N) :
    qplus (w + w') = omega w w' := by
  have h1 : qplus w = 1 := (Finset.mem_filter.1 hw).2
  have h2 : qplus w' = 1 := (Finset.mem_filter.1 hw').2
  rw [qplus_add, h1, h2, F_add_self, zero_add]

theorem ov_add (w w' : V N) (z z' : F) : ov w z + ov w' z' = mk 0 (z + z') (w + w') := by
  rw [ov, ov, mk_add, F_add_self]

theorem trace_O_part (g : V (N + 1) → ℤ) :
    (Mg (Os N) g * Mg (Os N) g * Mg (HQs N) g).trace.re =
      2 * ((Cm g)ᴴ * Cm g * Mg (Wn N) (gH g)).trace.re := by
  rw [Mg_eq_Mc, Mg_eq_Mc, trace_Mc3, Cm, Mc_conjTranspose, Mg_eq_Mc, trace_Mc3, re_two_pow_mul,
    re_two_pow_mul, pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
  congr 2
  rw [sum_Os]
  have inner : ∀ w ∈ Bs N, ∑ z : F, (∑ q ∈ Os N, if ov w z + q ∈ HQs N then
        (g (ov w z) : ℂ) * (g q : ℂ) * (g (ov w z + q) : ℂ) * iPow (ph (ov w z) q) else 0) =
      ∑ w' ∈ Bs N, ∑ z : F, ∑ z' : F, if ov w z + ov w' z' ∈ HQs N then
        (g (ov w z) : ℂ) * (g (ov w' z') : ℂ) * (g (ov w z + ov w' z') : ℂ) *
          iPow (ph (ov w z) (ov w' z')) else 0 := by
    intro w _
    simp_rw [sum_Os]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl inner, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  by_cases hw0 : w + w' = 0
  · have hW : w + w' ∉ Wn N := by simp [Wn, hw0]
    rw [if_neg hW]
    simp only [ov_add, mem_HQs_mk, hw0, ne_eq, not_true_eq_false, and_false, if_false,
      Finset.sum_const_zero, Complex.zero_re]
  · have hW : w + w' ∈ Wn N := by simp [Wn, hw0]
    rw [if_pos hW]
    have hk := key_term (fun z => (g (ov w z) : ℝ)) (fun z => (g (ov w' z) : ℝ)) (gH g (w + w'))
      (ph w w') (omega w w') (red_ph w w')
    simp only [Complex.ofReal_intCast] at hk
    simp only [zf]
    rw [← hk]
    congr 1
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    have hcond : ov w z + ov w' z' ∈ HQs N ↔ z + z' = omega w w' := by
      rw [ov_add, mem_HQs_mk, qplus_add_B hw hw']; simp [hw0]
    by_cases hz : z + z' = omega w w'
    · rw [if_pos (hcond.2 hz), if_pos hz, ov_add, hz]
      simp only [gH, hv, qplus_add_B hw hw', ov, ph_mk]
    · rw [if_neg (fun h => hz (hcond.1 h)), if_neg hz]


/-! ### C is antisymmetric, and its Frobenius norm -/

theorem add_self_fn {n : ℕ} (x : Fin n → F) : x + x = 0 := funext fun i => F_add_self _

theorem dot_snd_fst {n : ℕ} (a : V n) : dot a.2 a.1 = qplus a := by
  unfold dot qplus; refine Finset.sum_congr rfl fun k _ => ?_; ring

theorem pauli_transpose {n : ℕ} (a : V n) : (P a)ᵀ = iPow (dbl (qplus a)) • P a := by
  ext r c
  simp only [transpose_apply, P, of_apply, Matrix.smul_apply, smul_eq_mul]
  have hiff : c = r + a.1 ↔ r = c + a.1 := by
    constructor
    · intro h; rw [h, add_assoc, add_self_fn, add_zero]
    · intro h; rw [h, add_assoc, add_self_fn, add_zero]
  by_cases h : r = c + a.1
  · rw [if_pos (hiff.2 h), if_pos h, ← iPow_add, h, dot_add_right, dbl_add, dot_snd_fst]
    congr 1; ring
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]

theorem Cm_antisym (g : V (N + 1) → ℤ) : (Cm g)ᵀ = - Cm g := by
  unfold Cm Mc
  rw [transpose_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hq : qplus w = 1 := (Finset.mem_filter.1 hw).2
  rw [transpose_smul, pauli_transpose, hq, dbl_one, iPow_two, smul_smul, mul_neg_one, neg_smul]

theorem trace_CC (g : V (N + 1) → ℤ) (hg : IsPM g) :
    ((Cm g)ᴴ * Cm g).trace.re = 2 ^ N * (2 * (Bs N).card) := by
  rw [Cm, Mc_conjTranspose]
  unfold Mc
  rw [Finset.sum_mul_sum, trace_sum]
  simp_rw [trace_sum, smul_mul_smul_comm, trace_smul, trace_pauli_mul, smul_eq_mul, mul_ite, mul_zero]
  simp_rw [Finset.sum_ite_eq, Complex.re_sum]
  have : ∀ w ∈ Bs N, (if w ∈ Bs N then (starRingEnd ℂ) (zf g w) * zf g w * 2 ^ N else 0).re =
      2 ^ N * 2 := by
    intro w hw
    rw [if_pos hw, ← Complex.normSq_eq_conj_mul_self]
    rw [show ((Complex.normSq (zf g w) : ℂ) * 2 ^ N) = (((Complex.normSq (zf g w) * 2 ^ N : ℝ)) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]
    have hn : Complex.normSq (zf g w) = 2 := by
      rw [zf, Complex.normSq_apply]
      rcases hg (ov w 0) with h0 | h0 <;> rcases hg (ov w 1) with h1 | h1 <;>
        simp [h0, h1] <;> norm_num
    rw [hn]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### the completion bound -/

theorem zero_notin_QMs : (0 : V (N + 1)) ∉ QMs N := by simp [QMs]
theorem zero_notin_Wn : (0 : V N) ∉ Wn N := by simp [Wn]

theorem gH_pm {g : V (N + 1) → ℤ} (hg : IsPM g) : IsPM (gH g) := fun v => hg (hv v)

theorem card_Bas : Fintype.card (Bas N) = 2 ^ N := by simp [Fintype.card_fun, ZMod.card]

/-- **Completion bound (section–square law, Lean form).** For every assignment `s` of the elliptic
quadric on `N+1` qubits there are real numbers `μ` (the spectrum of the restricted W(2N−1,2)
operator) and two distinct indices `i ≠ j` with `Σμ = 0`, `Σμ² = 2^N |W|` and
`2^N (6|L| − 12|V(s)|) ≤ Σμ³ + 3·2^N (μ_i + μ_j) |B|`, `B = {q₊ = 1}`. -/
theorem completion (hN : 1 ≤ N) (s : V (N + 1) → F) :
    ∃ μ : Bas N → ℝ, ∃ i j, i ≠ j ∧ ∑ k, μ k = 0 ∧ ∑ k, μ k ^ 2 = 2 ^ N * (Wn N).card ∧
      (2 : ℝ) ^ N * (6 * ((configX (QMs N) zero_notin_QMs).lines.card : ℝ)
          - 12 * ((configX (QMs N) zero_notin_QMs).violated s).card) ≤
        ∑ k, μ k ^ 3 + 3 * 2 ^ N * (μ i + μ j) * (Bs N).card := by
  set g := gOf s
  have hg : IsPM g := gOf_pm s
  set Mp := Mg (Wn N) (gH g)
  have hMp : Mp.IsHermitian := Mg_hermitian _ _
  have hcard : 2 ≤ Fintype.card (Bas N) := by
    rw [card_Bas]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  obtain ⟨i, j, hij, hpair⟩ := AntisymSpectral.pair_bound hMp hcard (Cm g) (Cm_antisym g)
  refine ⟨hMp.eigenvalues, i, j, hij, ?_, ?_, ?_⟩
  · rw [AntisymSpectral.sum_eig, trace_Mg _ zero_notin_Wn, Complex.zero_re]
  · rw [AntisymSpectral.sum_eig_sq, trace_Mg_sq _ _ (gH_pm hg)]
    rw [show ((2 : ℂ) ^ N * ((Wn N).card : ℂ)) = (((2 : ℝ) ^ N * (Wn N).card : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  · -- the trace identity
    have h1 := trace_cube_viol (QMs N) zero_notin_QMs s
    rw [Mg_eq_Mc, trace_cube_split, ← Mg_eq_Mc, ← Mg_eq_Mc, trace_H_cube] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re] at h2
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h2
    rw [trace_O_part, ← AntisymSpectral.sum_eig_cube hMp] at h2
    have hOC : ((Cm g)ᴴ * Cm g * Mp).trace.re = (Mp * ((Cm g)ᴴ * Cm g)).trace.re := by
      rw [trace_mul_comm]
    rw [hOC] at h2
    rw [trace_CC g hg] at hpair
    have hre : ((2 : ℂ) ^ (N + 1) * (6 * ((configX (QMs N) zero_notin_QMs).lines.card : ℂ)
        - 12 * ((configX (QMs N) zero_notin_QMs).violated s).card)).re =
        2 ^ (N + 1) * (6 * ((configX (QMs N) zero_notin_QMs).lines.card : ℝ)
        - 12 * ((configX (QMs N) zero_notin_QMs).violated s).card) := by
      rw [re_two_pow_mul]; simp
    rw [hre] at h2
    rw [pow_succ] at h2
    have h2pos : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith [hpair, h2]

end PauliCtx.SectionSquare
