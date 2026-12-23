/-
AntisymSpectral.lean — the two linear-algebra lemmas behind the section–square law.

* `antisym_mulVec_sq` : if Cᵀ = −C then ‖Cv‖² ≤ ½‖C‖_F² ‖v‖².
* `pair_bound`        : for Hermitian M with eigenvalues μ and antisymmetric C,
                        Re tr(M C†C) ≤ (μ_i + μ_j)/2 · tr(C†C) for some i ≠ j.
* moment identities   : Σ μ^k = tr M^k for k = 1, 2, 3.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev

open Matrix Complex
open scoped ComplexOrder

namespace PauliCtx.AntisymSpectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- squared Euclidean norm of a complex vector -/
noncomputable def nsq (v : n → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

/-- squared Frobenius norm -/
noncomputable def fsq (C : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (C i j)

theorem nsq_nonneg (v : n → ℂ) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem fsq_nonneg (C : Matrix n n ℂ) : 0 ≤ fsq C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- the Lagrange-type identity used in the antisymmetric lemma -/
theorem lagrange_le (a b : n → ℂ) :
    ∑ i, ∑ j, Complex.normSq (a i * b j - a j * b i) ≤ 2 * nsq a * nsq b := by
  have hexp : ∀ i j, Complex.normSq (a i * b j - a j * b i) =
      Complex.normSq (a i) * Complex.normSq (b j) + Complex.normSq (a j) * Complex.normSq (b i)
        - 2 * ((a i * b j) * (starRingEnd ℂ) (a j * b i)).re := by
    intro i j
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul]
  simp_rw [hexp]
  have hcross : ∑ i, ∑ j, ((a i * b j) * (starRingEnd ℂ) (a j * b i)).re =
      Complex.normSq (∑ i, a i * (starRingEnd ℂ) (b i)) := by
    have hS : Complex.normSq (∑ i, a i * (starRingEnd ℂ) (b i)) =
        ((starRingEnd ℂ) (∑ i, a i * (starRingEnd ℂ) (b i)) * (∑ i, a i * (starRingEnd ℂ) (b i))).re := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hS, map_sum, Finset.sum_mul_sum]
    simp_rw [← Complex.re_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  have hsplit : ∀ i j, Complex.normSq (a i) * Complex.normSq (b j) + Complex.normSq (a j) * Complex.normSq (b i)
        - 2 * ((a i * b j) * (starRingEnd ℂ) (a j * b i)).re =
      Complex.normSq (a i) * Complex.normSq (b j) + Complex.normSq (a j) * Complex.normSq (b i)
        + (- 2 * ((a i * b j) * (starRingEnd ℂ) (a j * b i)).re) := by intro i j; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, Complex.normSq (a i) * Complex.normSq (b j) = nsq a * nsq b := by
    rw [nsq, nsq, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, Complex.normSq (a j) * Complex.normSq (b i) = nsq a * nsq b := by
    rw [Finset.sum_comm, h1]
  have h3 : ∑ i, ∑ j, (- 2 * ((a i * b j) * (starRingEnd ℂ) (a j * b i)).re) =
      -2 * Complex.normSq (∑ i, a i * (starRingEnd ℂ) (b i)) := by
    rw [← hcross, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2, h3]
  have := Complex.normSq_nonneg (∑ i, a i * (starRingEnd ℂ) (b i))
  linarith

/-- **Antisymmetric lemma**: `Cᵀ = −C ⇒ ‖Cv‖² ≤ ½‖C‖_F²‖v‖²`. -/
theorem antisym_mulVec_sq (C : Matrix n n ℂ) (hC : Cᵀ = -C) (v : n → ℂ) :
    nsq (C *ᵥ v) ≤ fsq C * nsq v / 2 := by
  set w := C *ᵥ v
  have hanti : ∀ i j, C j i = - C i j := by
    intro i j; have := congrFun (congrFun hC i) j; simpa using this
  -- ‖w‖² = Re Σ_ij conj(w_i) C_ij v_j
  have hw : (nsq w : ℂ) = ∑ i, ∑ j, (starRingEnd ℂ) (w i) * C i j * v j := by
    rw [nsq]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [w, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  -- antisymmetrise
  set z : n → n → ℂ := fun i j => ((starRingEnd ℂ) (w i) * v j - (starRingEnd ℂ) (w j) * v i) / 2
  have hz : ∑ i, ∑ j, (starRingEnd ℂ) (w i) * C i j * v j = ∑ i, ∑ j, C i j * z i j := by
    have hswap : ∑ i, ∑ j, (starRingEnd ℂ) (w i) * C i j * v j =
        - ∑ i, ∑ j, C i j * ((starRingEnd ℂ) (w j) * v i) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hanti j i]; ring
    have : ∑ i, ∑ j, C i j * z i j = (∑ i, ∑ j, (starRingEnd ℂ) (w i) * C i j * v j
        - ∑ i, ∑ j, C i j * ((starRingEnd ℂ) (w j) * v i)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z]; ring
    rw [this]; linear_combination hswap / 2
  -- real part bound by Cauchy–Schwarz
  have hre : nsq w ≤ ∑ i, ∑ j, ‖C i j‖ * ‖z i j‖ := by
    have : nsq w = (∑ i, ∑ j, C i j * z i j).re := by
      rw [← hz, ← hw, Complex.ofReal_re]
    rw [this, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (C i j * z i j).re ≤ ‖C i j * z i j‖ := Complex.re_le_norm _
      _ = ‖C i j‖ * ‖z i j‖ := norm_mul _ _
  have hcs : (∑ i, ∑ j, ‖C i j‖ * ‖z i j‖) ^ 2 ≤
      (∑ i, ∑ j, ‖C i j‖ ^ 2) * (∑ i, ∑ j, ‖z i j‖ ^ 2) := by
    simp_rw [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hC2 : ∑ i, ∑ j, ‖C i j‖ ^ 2 = fsq C := by
    simp [fsq, Complex.sq_norm]
  have hz2 : ∑ i, ∑ j, ‖z i j‖ ^ 2 ≤ nsq w * nsq v / 2 := by
    have hconj : nsq (fun i => (starRingEnd ℂ) (w i)) = nsq w := by simp [nsq]
    have hl := lagrange_le (fun i => (starRingEnd ℂ) (w i)) v
    rw [hconj] at hl
    have : ∀ i j, ‖z i j‖ ^ 2 =
        Complex.normSq ((starRingEnd ℂ) (w i) * v j - (starRingEnd ℂ) (w j) * v i) / 4 := by
      intro i j
      simp only [z, Complex.sq_norm, Complex.normSq_div]
      norm_num
    simp_rw [this, ← Finset.sum_div]
    linarith
  have hw0 := nsq_nonneg w
  have hv0 := nsq_nonneg v
  have hF0 := fsq_nonneg C
  have key : nsq w ^ 2 ≤ fsq C * (nsq w * nsq v / 2) := by
    have hsum0 : 0 ≤ ∑ i, ∑ j, ‖C i j‖ * ‖z i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    calc nsq w ^ 2 ≤ (∑ i, ∑ j, ‖C i j‖ * ‖z i j‖) ^ 2 := pow_le_pow_left₀ hw0 hre 2
      _ ≤ _ := hcs
      _ ≤ fsq C * (nsq w * nsq v / 2) := by
          rw [hC2]; exact mul_le_mul_of_nonneg_left hz2 hF0
  rcases hw0.lt_or_eq with hpos | hzero
  · have : nsq w * nsq w ≤ nsq w * (fsq C * nsq v / 2) := by nlinarith
    have := le_of_mul_le_mul_left this hpos
    linarith
  · rw [← hzero]; positivity


/-! ### the pair (Ky Fan) lemma -/

/-- a real lemma: weights in `[0, T/2]` summing to `T` pick up at most the top-two average. -/
theorem pair_real (hcard : 2 ≤ Fintype.card n) (μ r : n → ℝ) (T : ℝ)
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k ≤ T / 2) (hsum : ∑ k, r k = T) :
    ∃ i j, i ≠ j ∧ ∑ k, μ k * r k ≤ (μ i + μ j) / 2 * T := by
  have hne : (Finset.univ : Finset n).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ μ hne
  have hne2 : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.erase i) μ hne2
  refine ⟨i, j, (Finset.ne_of_mem_erase hj).symm, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ k ∈ Finset.univ.erase i, μ k * r k ≤ μ j * ∑ k ∈ Finset.univ.erase i, r k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hjmax k hk) (hr0 k)
  have hsum' : ∑ k ∈ Finset.univ.erase i, r k = T - r i := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [hsum'] at hrest
  have hij : μ j ≤ μ i := hi j (Finset.mem_univ _)
  have := hr1 i
  nlinarith

section spectral

variable {M : Matrix n n ℂ} (hM : M.IsHermitian)

/-- the unitary of eigenvectors, as a plain matrix -/
noncomputable def U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)

/-- the diagonal matrix of eigenvalues -/
noncomputable def D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ hM.eigenvalues)

theorem U_star_U : star (U hM) * U hM = 1 := Unitary.coe_star_mul_self _
theorem U_U_star : U hM * star (U hM) = 1 := Unitary.coe_mul_star_self _

theorem M_eq : M = U hM * D hM * star (U hM) := by
  have := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

theorem trace_conj (X : Matrix n n ℂ) : (U hM * X * star (U hM)).trace = X.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, U_star_U, Matrix.one_mul]

theorem trace_D_pow (k : ℕ) : ((D hM) ^ k).trace = ∑ i, ((hM.eigenvalues i ^ k : ℝ) : ℂ) := by
  rw [D, diagonal_pow, trace_diagonal]
  simp

theorem pow_conj_gen (M A Dm B : Matrix n n ℂ) (hM : M = A * Dm * B) (hBA : B * A = 1)
    (hAB : A * B = 1) (k : ℕ) : M ^ k = A * Dm ^ k * B := by
  induction k with
  | zero => simp [hAB]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul]

theorem M_pow (k : ℕ) : M ^ k = U hM * (D hM) ^ k * star (U hM) :=
  pow_conj_gen M _ _ _ (M_eq hM) (U_star_U hM) (U_U_star hM) k

theorem trace_pow_eq (k : ℕ) : (M ^ k).trace.re = ∑ i, hM.eigenvalues i ^ k := by
  rw [M_pow hM k, trace_conj, trace_D_pow, Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem sum_eig : ∑ i, hM.eigenvalues i = M.trace.re := by
  have := trace_pow_eq hM 1; simp at this; exact this.symm

theorem sum_eig_sq : ∑ i, hM.eigenvalues i ^ 2 = (M * M).trace.re := by
  rw [← trace_pow_eq hM 2, sq]

theorem sum_eig_cube : ∑ i, hM.eigenvalues i ^ 3 = (M * M * M).trace.re := by
  rw [← trace_pow_eq hM 3, pow_succ, sq]

theorem fsq_eq_trace (C : Matrix n n ℂ) : fsq C = (Cᴴ * C).trace.re := by
  rw [fsq, Finset.sum_comm, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- **Pair lemma** (the section–square inequality): for Hermitian `M` and antisymmetric `C`,
`Re tr(M C†C) ≤ (μ_i + μ_j)/2 · tr(C†C)` for two distinct eigenvalue indices `i ≠ j`. -/
theorem pair_bound (hcard : 2 ≤ Fintype.card n) (C : Matrix n n ℂ) (hC : Cᵀ = -C) :
    ∃ i j, i ≠ j ∧ (M * (Cᴴ * C)).trace.re ≤
      (hM.eigenvalues i + hM.eigenvalues j) / 2 * (Cᴴ * C).trace.re := by
  set W := C * U hM
  set r : n → ℝ := fun k => nsq (fun a => W a k)
  set T := (Cᴴ * C).trace.re
  -- tr(M C†C) = Σ μ_k r_k
  have htr : (M * (Cᴴ * C)).trace.re = ∑ k, hM.eigenvalues k * r k := by
    have h1 : (M * (Cᴴ * C)).trace = (D hM * (Wᴴ * W)).trace := by
      have hMe := M_eq hM
      have hW : W = C * U hM := rfl
      generalize U hM = Uh at hMe hW ⊢
      generalize D hM = Dh at hMe ⊢
      subst hMe
      rw [hW, conjTranspose_mul, Matrix.star_eq_conjTranspose]
      rw [show Uh * Dh * Uhᴴ * (Cᴴ * C) = Uh * (Dh * (Uhᴴ * Cᴴ * C)) by
        simp only [Matrix.mul_assoc]]
      rw [trace_mul_comm Uh]
      simp only [Matrix.mul_assoc]
    rw [h1, D, trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag, diagonal_mul, mul_apply]
    simp only [Function.comp_apply, conjTranspose_apply, star_def, RCLike.ofReal_eq_complex_ofReal]
    rw [Finset.mul_sum, Complex.re_sum]
    simp only [r, nsq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  -- Σ r_k = T
  have hsum : ∑ k, r k = T := by
    simp only [r, T, nsq]
    rw [Finset.sum_comm]
    change fsq W = _
    rw [fsq_eq_trace W]
    simp only [W, conjTranspose_mul]
    rw [show (U hM)ᴴ * Cᴴ * (C * U hM) = (U hM)ᴴ * ((Cᴴ * C) * U hM) by
      simp only [Matrix.mul_assoc]]
    rw [trace_mul_comm, Matrix.mul_assoc, show (U hM)ᴴ = star (U hM) from rfl, U_U_star, Matrix.mul_one]
  have hcol : ∀ k, (fun a => W a k) = C *ᵥ (fun b => U hM b k) := by
    intro k; ext a; simp [W, mul_apply, mulVec, dotProduct]
  have hunit : ∀ k, nsq (fun b => U hM b k) = 1 := by
    intro k
    have h := congrFun (congrFun (U_star_U hM) k) k
    rw [mul_apply, one_apply_eq] at h
    have h2 := congrArg Complex.re h
    rw [Complex.re_sum] at h2
    simp only [nsq]
    rw [Complex.one_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.star_apply, star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hr0 : ∀ k, 0 ≤ r k := fun k => nsq_nonneg _
  have hr1 : ∀ k, r k ≤ T / 2 := by
    intro k
    have := antisym_mulVec_sq C hC (fun b => U hM b k)
    rw [hunit, mul_one, fsq_eq_trace C] at this
    simp only [r]; rw [hcol k]; exact this
  obtain ⟨i, j, hij, h⟩ := pair_real hcard hM.eigenvalues r T hr0 hr1 hsum
  exact ⟨i, j, hij, htr ▸ h⟩

end spectral

end PauliCtx.AntisymSpectral
