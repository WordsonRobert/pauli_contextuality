/-
MagicLink.lean — item 5 of the seven-results run (R26): contextuality degree and maximal magic.

  * `eig_data`        : spectral data of a Hermitian matrix with a vector of Rayleigh quotient ≥ s:
                        a top eigenvalue E ≥ s and the other eigenvalues, with the first three power sums.
  * `cube_others_lower`: if every other eigenvalue is ≥ μ then
                        Σ_{others} x³ ≥ (2ν+μ)Q − (ν²+2νμ)S + (D−1)ν²μ   (from Σ (x−ν)²(x−μ) ≥ 0).
  * `others_cs`       : (S − x)² ≤ (D−2)(Q − x²) for every other eigenvalue x (Cauchy–Schwarz).
  * `sharp_cube_lower`: the sharpened one-eigenvalue bound (uses tr M; extremal spectrum {E, μ, ν^{D−2}}).
-/
import PauliContextuality.PhaseStates

open Matrix Complex Finset

namespace PauliCtx.Spectral

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Spectral data: a Hermitian matrix with a vector of Rayleigh quotient ≥ s has a top eigenvalue
`E = e j ≥ s`, and the power sums of the eigenvalues are the traces. -/
theorem eig_data (M : Matrix d d ℂ) (hM : M.IsHermitian) (v : d → ℂ) (hv : v ≠ 0) (s : ℝ)
    (hs : s * ∑ i, Complex.normSq (v i) ≤ (star v ⬝ᵥ (M *ᵥ v)).re) :
    ∃ (e : d → ℝ) (j : d), s ≤ e j ∧ (∀ i, e i ≤ e j) ∧ M.trace.re = ∑ i, e i ∧
      (M * M).trace.re = ∑ i, e i ^ 2 ∧ (M * M * M).trace.re = ∑ i, e i ^ 3 := by
  set e := hM.eigenvalues
  set U : Matrix d d ℂ := (hM.eigenvectorUnitary : Matrix d d ℂ)
  set D : Matrix d d ℂ := diagonal (RCLike.ofReal ∘ e)
  have hspec : M = U * D * star U := by
    have := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hpow : ∀ k : ℕ, (M ^ k).trace = (D ^ k).trace := by
    intro k
    have : M ^ k = U * D ^ k * star U := by
      induction k with
      | zero => simp [hUU']
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
    rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have h1 : M.trace.re = ∑ i, e i := by
    rw [show M = M ^ 1 by simp, hpow, trace_diag_pow, Complex.re_sum]
    exact sum_congr rfl fun i _ => by simp
  have h2 : (M * M).trace.re = ∑ i, e i ^ 2 := by
    rw [← sq, hpow, trace_diag_pow, Complex.re_sum]; exact sum_congr rfl fun i _ => Complex.ofReal_re _
  have h3 : (M * M * M).trace.re = ∑ i, e i ^ 3 := by
    rw [show M * M * M = M ^ 3 by simp [pow_succ], hpow, trace_diag_pow, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  set w := star U *ᵥ v
  have hquad : (star v ⬝ᵥ (M *ᵥ v)).re = ∑ i, e i * Complex.normSq (w i) := by
    have hw : star w = star v ᵥ* U := by
      simp only [w, star_mulVec]; rw [← star_eq_conjTranspose, star_star]
    have : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ (D *ᵥ w) := by
      rw [hw, hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    rw [this]
    simp only [D, dotProduct, mulVec_diagonal, Pi.star_apply, Function.comp_apply, star_def,
      Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self]; simp
  have hnorm : ∑ i, Complex.normSq (w i) = ∑ i, Complex.normSq (v i) := by
    rw [← normSq_sum_eq, ← normSq_sum_eq]
    congr 1
    simp only [w, star_mulVec]
    rw [dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, star_star, hUU', vecMul_one]
  have hne : Nonempty d := by
    by_contra h; rw [not_nonempty_iff] at h; exact hv (funext fun i => isEmptyElim i)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image univ e univ_nonempty
  have hS : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
      (single_le_sum (f := fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))
  have hR : ∑ i, e i * Complex.normSq (w i) ≤ e j * ∑ i, Complex.normSq (w i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i (mem_univ _)) (Complex.normSq_nonneg _)
  have hsE : s ≤ e j := by
    rw [hnorm] at hR
    exact le_of_mul_le_mul_right (by linarith) hS
  exact ⟨e, j, hsE, fun i => hj i (mem_univ _), h1, h2, h3⟩

/-- `Σ (x−ν)²(x−μ) ≥ 0` when all `x ≥ μ`, written as a lower bound for the cubic power sum. -/
theorem cube_others_lower {ι : Type*} (t : Finset ι) (x : ι → ℝ) (ν μ : ℝ) (hμ : ∀ i ∈ t, μ ≤ x i) :
    (2 * ν + μ) * ∑ i ∈ t, x i ^ 2 - (ν ^ 2 + 2 * ν * μ) * ∑ i ∈ t, x i + t.card * (ν ^ 2 * μ) ≤
      ∑ i ∈ t, x i ^ 3 := by
  have h : 0 ≤ ∑ i ∈ t, (x i - ν) ^ 2 * (x i - μ) :=
    sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (by linarith [hμ i hi])
  have e : ∑ i ∈ t, (x i - ν) ^ 2 * (x i - μ) = ∑ i ∈ t, x i ^ 3 - (2 * ν + μ) * ∑ i ∈ t, x i ^ 2 +
      (ν ^ 2 + 2 * ν * μ) * ∑ i ∈ t, x i - t.card * (ν ^ 2 * μ) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- Cauchy–Schwarz for one of the other eigenvalues. -/
theorem others_cs {ι : Type*} [DecidableEq ι] (t : Finset ι) (x : ι → ℝ) {i : ι} (hi : i ∈ t) :
    (∑ k ∈ t, x k - x i) ^ 2 ≤ ((t.card : ℝ) - 1) * (∑ k ∈ t, x k ^ 2 - x i ^ 2) := by
  have hs := sum_erase_add t x hi
  have hs2 := sum_erase_add t (fun k => x k ^ 2) hi
  have hc := sq_sum_le_card_mul_sum_sq (s := t.erase i) (f := x)
  have hcard : ((t.erase i).card : ℝ) = t.card - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩)]; simp
  rw [hcard] at hc
  have e1 : ∑ k ∈ t, x k - x i = ∑ k ∈ t.erase i, x k := by linarith
  have e2 : ∑ k ∈ t, x k ^ 2 - x i ^ 2 = ∑ k ∈ t.erase i, x k ^ 2 := by linarith
  rw [e1, e2]; exact hc

/-- **Sharpened one-eigenvalue bound.** Let `M` be Hermitian of size `D`, `v ≠ 0` with Rayleigh quotient
≥ s. Then there is a top eigenvalue `E ≥ s`, `E² ≤ tr M²`, such that for all `ν, μ`: if every real `x` with
`(tr M − E − x)² ≤ (D − 2)(tr M² − E² − x²)` satisfies `μ ≤ x`, then
`tr M³ ≥ E³ + (2ν+μ)(tr M² − E²) − (ν²+2νμ)(tr M − E) + (D − 1)ν²μ`. -/
theorem sharp_cube_lower (M : Matrix d d ℂ) (hM : M.IsHermitian) (v : d → ℂ) (hv : v ≠ 0) (s : ℝ)
    (hs : s * ∑ i, Complex.normSq (v i) ≤ (star v ⬝ᵥ (M *ᵥ v)).re) :
    ∃ E : ℝ, s ≤ E ∧ E ^ 2 ≤ (M * M).trace.re ∧ ∀ ν μ : ℝ,
      (∀ x : ℝ, (M.trace.re - E - x) ^ 2 ≤ ((Fintype.card d : ℝ) - 2) * ((M * M).trace.re - E ^ 2 - x ^ 2) →
        μ ≤ x) →
      E ^ 3 + (2 * ν + μ) * ((M * M).trace.re - E ^ 2) - (ν ^ 2 + 2 * ν * μ) * (M.trace.re - E) +
        ((Fintype.card d : ℝ) - 1) * (ν ^ 2 * μ) ≤ (M * M * M).trace.re := by
  obtain ⟨e, j, hsE, -, h1, h2, h3⟩ := eig_data M hM v hv s hs
  refine ⟨e j, hsE, ?_, fun ν μ hμ => ?_⟩
  · rw [h2]; exact single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  set t := univ.erase j
  have hS : ∑ i ∈ t, e i = M.trace.re - e j := by
    rw [h1]; linarith [add_sum_erase univ e (mem_univ j)]
  have hQ : ∑ i ∈ t, e i ^ 2 = (M * M).trace.re - e j ^ 2 := by
    rw [h2]; linarith [add_sum_erase univ (fun i => e i ^ 2) (mem_univ j)]
  have hC : (M * M * M).trace.re = e j ^ 3 + ∑ i ∈ t, e i ^ 3 := by
    rw [h3]; exact (add_sum_erase univ (fun i => e i ^ 3) (mem_univ j)).symm
  have htc : (t.card : ℝ) = Fintype.card d - 1 := by
    haveI : Nonempty d := ⟨j⟩
    rw [card_erase_of_mem (mem_univ j), card_univ, Nat.cast_sub Fintype.card_pos]; simp
  have hall : ∀ i ∈ t, μ ≤ e i := by
    intro i hi
    apply hμ
    have := others_cs t e hi
    rw [hS, hQ, htc] at this
    have e' : ((Fintype.card d : ℝ) - 1 - 1) = (Fintype.card d : ℝ) - 2 := by ring
    rw [e'] at this; exact this
  have hlow := cube_others_lower t e ν μ hall
  rw [hS, hQ, htc] at hlow
  rw [hC]; linarith

end PauliCtx.Spectral
