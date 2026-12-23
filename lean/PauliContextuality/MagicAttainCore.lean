/-
MagicAttainCore.lean — Gaussian-integer coefficient arithmetic for sums of Pauli matrices.
A coefficient table `A : V N → ℤ × ℤ` stands for `toMat A = Σ_c (A c) • P c`; `cmul` multiplies two such sums
exactly (`toMat_cmul`), so a polynomial identity in a Pauli sum can be checked on the 4^N coefficients.
-/
import PauliContextuality.MagicExact
import PauliContextuality.GeoBounds

open Matrix Complex Finset

namespace PauliCtx.Spectral

variable {N : ℕ}

abbrev GZ := ℤ × ℤ

def gmul (x y : GZ) : GZ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def gI (k : ZMod 4) : GZ :=
  if k.val = 0 then (1, 0) else if k.val = 1 then (0, 1) else if k.val = 2 then (-1, 0) else (0, -1)

def toCx (x : GZ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * I

theorem toCx_add (x y : GZ) : toCx (x + y) = toCx x + toCx y := by
  simp [toCx]; ring

theorem toCx_zero : toCx 0 = 0 := by simp [toCx]

theorem toCx_sum {ι : Type*} (s : Finset ι) (f : ι → GZ) : toCx (∑ i ∈ s, f i) = ∑ i ∈ s, toCx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toCx_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, toCx_add, ih]

theorem toCx_gmul (x y : GZ) : toCx (gmul x y) = toCx x * toCx y := by
  simp only [toCx, gmul]; push_cast; ring_nf; rw [I_sq]; ring

theorem toCx_gI (k : ZMod 4) : toCx (gI k) = iPow k := by
  unfold gI iPow
  have hm : k.val < 4 := ZMod.val_lt k
  generalize k.val = m at hm ⊢
  interval_cases m <;> simp [toCx, pow_succ, I_mul_I]

theorem toCx_smul (n : ℤ) (x : GZ) : toCx (n • x) = (n : ℂ) * toCx x := by
  simp [toCx]; ring

/-- the matrix a coefficient table stands for -/
noncomputable def toMat (A : V N → GZ) : Matrix (Bas N) (Bas N) ℂ := ∑ c, toCx (A c) • P c

/-- exact product of two Pauli sums -/
def cmul (A B : V N → GZ) : V N → GZ :=
  fun c => ∑ a, gmul (gmul (A a) (B (a + c))) (gI (ph a (a + c)))

theorem toMat_cmul (A B : V N → GZ) : toMat (cmul A B) = toMat A * toMat B := by
  unfold toMat cmul
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, pauli_mul, smul_smul]
  -- reindex the inner sum b ↦ c = a + b
  have hre : ∀ a : V N, (∑ b, (toCx (A a) * toCx (B b) * iPow (ph a b)) • P (a + b)) =
      ∑ c, (toCx (A a) * toCx (B (a + c)) * iPow (ph a (a + c))) • P c := by
    intro a
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun b => ?_)
    simp only [Equiv.coe_addLeft]
    have : a + (a + b) = b := by rw [← add_assoc, add_self_V, zero_add]
    rw [this]
  simp_rw [hre]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, toCx_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [toCx_gmul, toCx_gmul, toCx_gI]

theorem toMat_add (A B : V N → GZ) : toMat (A + B) = toMat A + toMat B := by
  unfold toMat; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_; rw [Pi.add_apply, toCx_add, add_smul]

theorem toMat_smul (n : ℤ) (A : V N → GZ) : toMat (n • A) = (n : ℂ) • toMat A := by
  unfold toMat; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_; rw [Pi.smul_apply, toCx_smul, smul_smul]

/-- the identity -/
def delta0 : V N → GZ := fun c => if c = 0 then (1, 0) else 0

theorem toMat_delta0 : toMat (delta0 : V N → GZ) = 1 := by
  unfold toMat delta0
  rw [Finset.sum_eq_single 0]
  · simp [toCx, P_zero]
  · intro b _ hb; simp [hb, toCx]
  · simp

/-- the coefficient table of `Mg X g` -/
def coefOf (X : Finset (V N)) (g : V N → ℤ) : V N → GZ := fun c => if c ∈ X then (g c, 0) else 0

theorem toMat_coefOf (X : Finset (V N)) (g : V N → ℤ) : toMat (coefOf X g) = Mg X g := by
  unfold toMat coefOf Mg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ X)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ c ∈ Finset.univ.filter (fun c => c ∉ X), toCx (if c ∈ X then ((g c : ℤ), (0 : ℤ)) else 0) • P c = 0 :=
    Finset.sum_eq_zero fun c hc => by
      rw [Finset.mem_filter] at hc; rw [if_neg hc.2, toCx_zero, zero_smul]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [if_pos hc]; simp [toCx]

/-- **cubic ⇒ eigenvector.** If `M³ = αM² + βM + γ` with the roots `−3, l, l'`, and
`B = M² + (3 − l')M − 3l'` is nonzero, a column of `B` is an eigenvector of `M` for `l`. -/
theorem eigvec_of_cubic {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (l l' : ℂ)
    (hP : M * (M * M) = (l + l' - 3) • (M * M) + (3 * l + 3 * l' - l * l') • M + (-3 * l * l') • (1 : Matrix n n ℂ))
    (hB : (M * M + (3 - l') • M - (3 * l') • (1 : Matrix n n ℂ)).trace ≠ 0) :
    ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = l • v := by
  set B := M * M + (3 - l') • M - (3 * l') • (1 : Matrix n n ℂ) with hBdef
  have hMB : M * B = l • B := by
    ext i k
    have h := congrFun (congrFun hP i) k
    simp only [hBdef, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [h]; ring
  by_contra hno
  push Not at hno
  apply hB
  have hB0 : B = 0 := by
    ext i j
    by_cases hcol : B *ᵥ Pi.single j 1 = 0
    · have := congrFun hcol i
      simpa [Matrix.mulVec_single_one] using this
    · have := hno _ hcol
      exfalso; apply this
      rw [Matrix.mulVec_mulVec, hMB, Matrix.smul_mulVec]
  rw [hB0, Matrix.trace_zero]

theorem dot_star_self_re {n : Type*} [Fintype n] (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re, Complex.normSq_apply]

/-- **eigenvector ⇒ state.** An eigenvector of `Mg X g` for the eigenvalue `l` has restricted
stabiliser norm at least `l‖v‖²`. -/
theorem stabnorm_ge_of_eig (X : Finset (V N)) (g : V N → ℤ) (hg : ∀ a, g a = 1 ∨ g a = -1)
    (l : ℝ) (v : Bas N → ℂ) (hv : Mg X g *ᵥ v = (l : ℂ) • v) :
    l * ∑ i, Complex.normSq (v i) ≤ ∑ a ∈ X, |ev v a| := by
  have hq := quad_Mg' X g v
  rw [hv, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dot_star_self_re] at hq
  rw [hq]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases hg a with h | h <;> rw [h]
  · simp [le_abs_self]
  · simp [neg_le_abs]

end PauliCtx.Spectral
