/-
SectionAsym.lean — an all-N consequence of the section–square law:
  100 (|L| − 2 deg Q⁻(2N+1,2))² ≤ 28 · 128^N,
i.e. deg Q⁻(2N+1,2) ≥ |L|/2 − 0.2646 · 2^{7N/2}  (|L| ≈ 4^{2N}/3), for every N ≥ 1.
The ASY-2 spectral bound gives the deficit ≈ (1/3) 2^{7N/2}; the sharp section–square constant is √2/6 ≈ 0.2357.
-/
import PauliContextuality.SectionCount
import PauliContextuality.Bounds

open Matrix

namespace PauliCtx.SectionSquare

open Spectral Config

theorem QMs_asym {N : ℕ} (hN : 1 ≤ N) :
    100 * (((configX (QMs N) zero_notin_QMs).lines.card : ℝ)
      - 2 * (configX (QMs N) zero_notin_QMs).deg) ^ 2 ≤ 28 * 128 ^ N := by
  set C := configX (QMs N) zero_notin_QMs with hC
  obtain ⟨s, hs⟩ := C.exists_opt
  obtain ⟨μ, i, j, hij, h1, h2, hmain⟩ := completion hN s
  rw [← hC, hs] at hmain
  have hhalf : 2 * C.deg ≤ C.lines.card := deg_le_half C
  have hhalfR : (2 : ℝ) * C.deg ≤ C.lines.card := by exact_mod_cast hhalf
  set d : ℝ := (2 : ℝ) ^ N with hd
  have hd1 : (1 : ℝ) ≤ d := one_le_pow₀ (by norm_num)
  have h4 : ((4 : ℝ) ^ N) = d ^ 2 := by rw [hd, ← pow_mul, mul_comm, pow_mul]; norm_num
  -- Q = Σ μ² = d (d² − 1)
  set Q : ℝ := ∑ k, μ k ^ 2 with hQ
  have hQv : Q = d * (d ^ 2 - 1) := by
    rw [h2, card_Wn]
    have : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub this]; push_cast; rw [h4]
  -- c = 3 d |B| ≤ (3/2) d³
  have hB : (2 : ℝ) * (Bs N).card = d ^ 2 - d := by
    have := two_mul_card_Bs N
    have : ((2 * (Bs N).card : ℤ) : ℝ) = ((4 ^ N - 2 ^ N : ℤ) : ℝ) := by rw [this]
    push_cast at this; rw [this, h4]
  set c : ℝ := 3 * d * (Bs N).card with hc
  have hc0 : 0 ≤ c := by positivity
  have hcle : c ≤ 3 / 2 * d ^ 3 := by
    have : c = 3 / 2 * d * (d ^ 2 - d) := by rw [hc, ← hB]; ring
    rw [this]; nlinarith
  have hQle : Q ≤ d ^ 3 := by rw [hQv]; nlinarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  set r : ℝ := Real.sqrt Q with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = Q := Real.sq_sqrt hQ0
  -- Σ μ³ ≤ r Q
  have hk : ∀ k, μ k ^ 2 ≤ Q := fun k =>
    Finset.single_le_sum (f := fun k => μ k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ k)
  have hcube : ∑ k, μ k ^ 3 ≤ r * Q := by
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hle : μ k ≤ r := by
      have : μ k ^ 2 ≤ r ^ 2 := by rw [hrr]; exact hk k
      nlinarith [sq_nonneg (μ k + r)]
    nlinarith [sq_nonneg (μ k)]
  -- μ_i + μ_j ≤ 1.4143 r
  have hij2 : μ i ^ 2 + μ j ^ 2 ≤ Q := by
    have hsub : ({i, j} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => μ k ^ 2) hsub
      (fun k _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hij] at this
  have hu : μ i + μ j ≤ 14143 / 10000 * r := by
    have h2r : (μ i + μ j) ^ 2 ≤ (14143 / 10000 * r) ^ 2 := by nlinarith [sq_nonneg (μ i - μ j)]
    nlinarith [sq_nonneg (μ i + μ j + 14143 / 10000 * r)]
  -- assemble
  set D : ℝ := (C.lines.card : ℝ) - 2 * C.deg with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have hmain' : 6 * d * D ≤ r * (Q + 14143 / 10000 * c) := by
    have e : d * (6 * (C.lines.card : ℝ) - 12 * C.deg) = 6 * d * D := by rw [hD]; ring
    have e2 : 3 * d * (μ i + μ j) * (Bs N).card = c * (μ i + μ j) := by rw [hc]; ring
    rw [e, e2] at hmain
    nlinarith [mul_le_mul_of_nonneg_left hu hc0]
  have hsq : (6 * d * D) ^ 2 ≤ (r * (Q + 14143 / 10000 * c)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmain' 2
  have hR : (r * (Q + 14143 / 10000 * c)) ^ 2 ≤ d ^ 3 * (d ^ 3 + 14143 / 10000 * (3 / 2 * d ^ 3)) ^ 2 := by
    rw [mul_pow, hrr]
    have h3 : Q + 14143 / 10000 * c ≤ d ^ 3 + 14143 / 10000 * (3 / 2 * d ^ 3) := by linarith
    have h3' : (Q + 14143 / 10000 * c) ^ 2 ≤ (d ^ 3 + 14143 / 10000 * (3 / 2 * d ^ 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    exact mul_le_mul hQle h3' (by positivity) (by positivity)
  have h128 : (128 : ℝ) ^ N = d ^ 7 := by rw [hd, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h128]
  have hd2 : 0 < d ^ 2 := by positivity
  have e1 : (6 * d * D) ^ 2 = d ^ 2 * (36 * D ^ 2) := by ring
  have e2 : d ^ 3 * (d ^ 3 + 14143 / 10000 * (3 / 2 * d ^ 3)) ^ 2
      = (1 + 14143 / 10000 * (3 / 2)) ^ 2 * d ^ 9 := by ring
  have e3 : d ^ 2 * (9744 / 1000 * d ^ 7) = 9744 / 1000 * d ^ 9 := by ring
  have hd9 : 0 ≤ d ^ 9 := by positivity
  have hnum : (1 + 14143 / 10000 * (3 / 2) : ℝ) ^ 2 ≤ 9744 / 1000 := by norm_num
  have key : d ^ 2 * (36 * D ^ 2) ≤ d ^ 2 * (9744 / 1000 * d ^ 7) := by
    rw [← e1, e3]
    calc (6 * d * D) ^ 2 ≤ _ := hsq
      _ ≤ _ := hR
      _ = _ := e2
      _ ≤ 9744 / 1000 * d ^ 9 := mul_le_mul_of_nonneg_right hnum hd9
  have h36 : 36 * D ^ 2 ≤ 9744 / 1000 * d ^ 7 := le_of_mul_le_mul_left key hd2
  have hd7 : 0 ≤ d ^ 7 := by positivity
  linarith

end PauliCtx.SectionSquare
