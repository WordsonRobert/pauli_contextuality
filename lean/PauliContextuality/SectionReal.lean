/-
SectionReal.lean — the real-variable reduction behind the section–square bound.

For a real vector μ on a finite set with ∑ μ = 0 and ∑ μ² = Q, and two distinguished
coordinates i ≠ j, the cube sum over the remaining m coordinates is controlled by the
"one large, rest equal" cubic lemma:  centred w with ∑ w² = T and m Y² = (m-1) T, Y ≥ 0, gives
  (m-1) ∑ w³ ≤ (m-2) T Y.
-/
import Mathlib

namespace PauliCtx.SectionReal

open Finset

variable {ι : Type*} [DecidableEq ι]

theorem coord_sq_le (R : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ R, w k = 0) {k : ι} (hk : k ∈ R) :
    (R.card : ℝ) * w k ^ 2 ≤ ((R.card : ℝ) - 1) * ∑ l ∈ R, w l ^ 2 := by
  have h1 : ∑ l ∈ R.erase k, w l = - w k := by
    have := Finset.add_sum_erase R w hk; linarith
  have h2 : ∑ l ∈ R.erase k, w l ^ 2 = ∑ l ∈ R, w l ^ 2 - w k ^ 2 := by
    have := Finset.add_sum_erase R (fun l => w l ^ 2) hk; linarith
  have h3 := sq_sum_le_card_mul_sum_sq (s := R.erase k) (f := w)
  have hc : 1 ≤ R.card := Finset.card_pos.2 ⟨k, hk⟩
  rw [h1, h2, Finset.card_erase_of_mem hk, Nat.cast_sub hc] at h3
  push_cast at h3
  nlinarith

/-- **Cubic lemma.** -/
theorem cubic_le (R : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ R, w k = 0) (T Y : ℝ)
    (hT : ∑ k ∈ R, w k ^ 2 = T) (hY : 0 ≤ Y)
    (hYT : (R.card : ℝ) * Y ^ 2 = ((R.card : ℝ) - 1) * T) (hc : 2 ≤ R.card) :
    ((R.card : ℝ) - 1) * ∑ k ∈ R, w k ^ 3 ≤ ((R.card : ℝ) - 2) * T * Y := by
  have hM2 : (2:ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hc
  set M : ℝ := (R.card : ℝ) with hM
  have hle : ∀ k ∈ R, w k ≤ Y := by
    intro k hk
    have h := coord_sq_le R w hw hk
    rw [← hM, hT, ← hYT] at h
    have h' : w k ^ 2 ≤ Y ^ 2 := le_of_mul_le_mul_left h (by linarith)
    nlinarith
  have hsum : ∑ k ∈ R, (w k - Y) * ((M - 1) * w k + Y) ^ 2 ≤ 0 :=
    Finset.sum_nonpos (fun k hk =>
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle k hk)) (sq_nonneg _))
  have hexp : ∀ k, (w k - Y) * ((M - 1) * w k + Y) ^ 2 = (M - 1) ^ 2 * w k ^ 3
      + ((2 * (M - 1) - (M - 1) ^ 2) * Y) * w k ^ 2 + ((1 - 2 * (M - 1)) * Y ^ 2) * w k - Y ^ 3 :=
    fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => hexp k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw, hT,
    Finset.sum_const, nsmul_eq_mul, ← hM] at hsum
  have hY3 : M * Y ^ 3 = (M - 1) * T * Y := by
    rw [show M * Y ^ 3 = (M * Y ^ 2) * Y by ring, hYT]
  by_contra hcon
  push Not at hcon
  have := mul_pos (by linarith : (0:ℝ) < M - 1)
    (by linarith : 0 < (M - 1) * ∑ k ∈ R, w k ^ 3 - (M - 2) * T * Y)
  nlinarith

/-- **Two-coordinate reduction.** -/
theorem reduce [Fintype ι] (μ : ι → ℝ) (i j : ι) (hij : i ≠ j) (m : ℕ)
    (hcard : Fintype.card ι = m + 2) (hm : 2 ≤ m) (Q : ℝ)
    (h1 : ∑ k, μ k = 0) (h2 : ∑ k, μ k ^ 2 = Q) :
    ∃ a T Y : ℝ, 0 ≤ Y ∧ (m : ℝ) * a = -(μ i + μ j) ∧ T + m * a ^ 2 = Q - μ i ^ 2 - μ j ^ 2 ∧
      (m : ℝ) * Y ^ 2 = (m - 1) * T ∧
      ((m : ℝ) - 1) * (∑ k, μ k ^ 3 - μ i ^ 3 - μ j ^ 3 - 3 * a * T - m * a ^ 3)
        ≤ ((m : ℝ) - 2) * T * Y := by
  set R : Finset ι := (Finset.univ.erase i).erase j with hR
  have hjm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
  have hRc : R.card = m := by
    rw [hR, Finset.card_erase_of_mem hjm, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]; omega
  have split : ∀ f : ι → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ R, f k := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hjm]; ring
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set a : ℝ := (∑ k ∈ R, μ k) / m with ha
  have hRa : ∑ k ∈ R, μ k = m * a := by rw [ha]; field_simp
  set w : ι → ℝ := fun k => μ k - a with hw
  have hw0 : ∑ k ∈ R, w k = 0 := by
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hRc, hRa]; ring
  set T : ℝ := ∑ k ∈ R, w k ^ 2 with hT
  have hT' : T = ∑ k ∈ R, μ k ^ 2 - m * a ^ 2 := by
    have : ∀ k, w k ^ 2 = μ k ^ 2 - 2 * a * μ k + a ^ 2 := fun k => by simp only [hw]; ring
    rw [hT, Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hRa, Finset.sum_const, nsmul_eq_mul, hRc]; ring
  have hcube : ∑ k ∈ R, μ k ^ 3 = ∑ k ∈ R, w k ^ 3 + 3 * a * T + m * a ^ 3 := by
    have : ∀ k, μ k ^ 3 = w k ^ 3 + 3 * a * w k ^ 2 + 3 * a ^ 2 * w k + a ^ 3 :=
      fun k => by simp only [hw]; ring
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw0, ← hT, Finset.sum_const,
      nsmul_eq_mul, hRc]; ring
  have hTnn : 0 ≤ T := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  set Y : ℝ := Real.sqrt ((m - 1) * T / m) with hY
  have hm1 : (0:ℝ) ≤ m - 1 := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hYsq : (m : ℝ) * Y ^ 2 = (m - 1) * T := by
    rw [hY, Real.sq_sqrt (div_nonneg (mul_nonneg hm1 hTnn) hm0.le)]; field_simp
  have hcub := cubic_le R w hw0 T Y rfl (Real.sqrt_nonneg _) (by rw [hRc]; exact hYsq)
    (by rw [hRc]; exact hm)
  rw [hRc] at hcub
  refine ⟨a, T, Y, Real.sqrt_nonneg _, ?_, ?_, hYsq, ?_⟩
  · have := split μ; rw [h1, hRa] at this; linarith
  · have := split (fun k => μ k ^ 2); rw [h2] at this; rw [hT']; linarith
  · have := split (fun k => μ k ^ 3); rw [this, hcube]
    have e : μ i ^ 3 + μ j ^ 3 + (∑ k ∈ R, w k ^ 3 + 3 * a * T + ↑m * a ^ 3) - μ i ^ 3 - μ j ^ 3
        - 3 * a * T - ↑m * a ^ 3 = ∑ k ∈ R, w k ^ 3 := by ring
    rw [e]; exact hcub

end PauliCtx.SectionReal
