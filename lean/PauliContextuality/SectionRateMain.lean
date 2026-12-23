/-
SectionRateMain.lean — the elliptic quadric meets the full-space floor:
  for every N ≥ 1,   2^N (|L| − 2 deg Q⁻(2N+1,2))² ≤ 2 |L|²,
i.e. deg Q⁻(2N+1,2)/|L| ≥ 1/2 − 1/√(2^{N+1}): the same rate, with the same constant 1, that the spectral
bound gives for the whole symplectic space W(2N+1,2) on N+1 qubits (`Spectral.W_lower`).
-/
import PauliContextuality.SectionRate

open Matrix

namespace PauliCtx.SectionSquare

open Spectral Config SectionRate

set_option maxHeartbeats 1000000 in
theorem QMs_rate_ge3 {N : ℕ} (hN : 3 ≤ N) :
    (((configX (QMs N) zero_notin_QMs).lines.card : ℝ)
      - 2 * (configX (QMs N) zero_notin_QMs).deg) ^ 2 * 2 ^ N
      ≤ 2 * ((configX (QMs N) zero_notin_QMs).lines.card : ℝ) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  set C := configX (QMs N) zero_notin_QMs with hC
  obtain ⟨s, hs⟩ := C.exists_opt
  obtain ⟨μ, i, j, hij, h1, h2, hmain⟩ := completion hN1 s
  rw [← hC, hs] at hmain
  have hhalfR : (2 : ℝ) * C.deg ≤ C.lines.card := by exact_mod_cast deg_le_half C
  -- sizes
  have h2N : 8 ≤ 2 ^ N := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  set d : ℝ := (2 : ℝ) ^ N with hd
  have hd8 : (8 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2N
  have h4 : ((4 : ℝ) ^ N) = d ^ 2 := by rw [hd, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hQv : ∑ k, μ k ^ 2 = d * (d ^ 2 - 1) := by
    rw [h2, card_Wn]
    have : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub this]; push_cast; rw [h4]
  have hB : (2 : ℝ) * (Bs N).card = d ^ 2 - d := by
    have := two_mul_card_Bs N
    have : ((2 * (Bs N).card : ℤ) : ℝ) = ((4 ^ N - 2 ^ N : ℤ) : ℝ) := by rw [this]
    push_cast at this; rw [this, h4]
  -- |L| = (d² − 1)(2d + 1)(d − 2)/6
  have hL : (C.lines.card : ℝ) = (d ^ 2 - 1) * (2 * d + 1) * (d - 2) / 6 := by
    have hl := lines_QMs hN1
    rw [← hC] at hl
    have hb1 : 1 ≤ (Bs N).card := by
      have : (8 : ℝ) ≤ 2 * (Bs N).card := by rw [hB]; nlinarith
      have : (4 : ℝ) ≤ (Bs N).card := by linarith
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (Bs N).card)
    have h41 : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    have h44 : 4 ≤ 4 ^ N := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN1
    have hlR : (12 : ℝ) * C.lines.card
        = ((4 : ℝ) ^ N - 1) * ((4 : ℝ) ^ N - 4) + 12 * ((Bs N).card * ((Bs N).card - 1)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hl
      push_cast [Nat.cast_sub h41, Nat.cast_sub h44, Nat.cast_sub hb1] at this
      linarith
    rw [h4] at hlR
    have hBv : ((Bs N).card : ℝ) = (d ^ 2 - d) / 2 := by linarith
    rw [hBv] at hlR
    linarith
  -- the reduction, with m = 2^N − 2
  obtain ⟨m, hmN⟩ : ∃ m : ℕ, 2 ^ N = m + 2 := ⟨2 ^ N - 2, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hmR : (m : ℝ) = d - 2 := by
    have : ((2 ^ N : ℕ) : ℝ) = (m : ℝ) + 2 := by exact_mod_cast hmN
    push_cast at this; rw [hd]; linarith
  obtain ⟨a, T, Y, hY, e1, e2, e3, e4⟩ := SectionReal.reduce μ i j hij m
    (by rw [card_Bas]; exact hmN) hm2 _ h1 rfl
  rw [hmR] at e1 e2 e3 e4
  have hm6 : (6 : ℝ) ≤ d - 2 := by linarith
  set c : ℝ := 3 / 2 * (d - 2 + 2) ^ 2 * (d - 2 + 1) with hc
  have hcB : 3 * d * (μ i + μ j) * (Bs N).card = c * (μ i + μ j) := by
    have : ((Bs N).card : ℝ) = (d ^ 2 - d) / 2 := by linarith
    rw [this, hc]; ring
  obtain ⟨hF, hP⟩ := Gform (d - 2) (∑ k, μ k ^ 2) c (μ i) (μ j) a T Y (∑ k, μ k ^ 3) hm6 hY e1 e2 e3 e4
  set q : ℝ := Real.sqrt (∑ k, μ k ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ ∑ k, μ k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hqq : q ^ 2 = ∑ k, μ k ^ 2 := Real.sq_sqrt hQ0
  rw [← hqq] at hF hP
  have hqv : q ^ 2 = (d - 2 + 2) * ((d - 2 + 2) ^ 2 - 1) := by rw [hqq, hQv]; ring
  -- the main inequality: d (6|L| − 12 deg) ≤ G
  set D : ℝ := (C.lines.card : ℝ) - 2 * C.deg with hD
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  set G := (-1 / 2 - 3 / (2 * (d - 2)) - 1 / (d - 2) ^ 2) * (μ i + μ j) ^ 3
      + (3 / 2 * q ^ 2 + c) * (μ i + μ j)
      - (3 / 2 + 3 / (d - 2)) * (d - 2) / (d - 2 - 1) * (μ i + μ j) * Y ^ 2
      + (d - 2 - 2) * (d - 2) / (d - 2 - 1) ^ 2 * Y ^ 3 with hGdef
  have hmain' : 6 * d * D ≤ G := by
    have e : d * (6 * (C.lines.card : ℝ) - 12 * C.deg) = 6 * d * D := by rw [hD]; ring
    rw [e, hcB] at hmain
    linarith only [hmain, hF]
  have hG0 : 0 ≤ G := le_trans (by positivity) hmain'
  have hGb := Gbound (d - 2) (μ i + μ j) Y q c hm6 hq0 hqv (by rw [hc]) hY hP hG0
  have hLm : ((d - 2 + 2) ^ 2 - 1) * (2 * (d - 2 + 2) + 1) * (d - 2) / 6 = (C.lines.card : ℝ) := by
    rw [hL]; ring
  rw [hLm, show d - 2 + 2 = d by ring] at hGb
  have hGb' : G ^ 2 ≤ 72 * d * (C.lines.card : ℝ) ^ 2 := by rw [hGdef]; exact hGb
  have hsq : (6 * d * D) ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by positivity) hmain' 2
  have hd0 : 0 < d := by linarith
  have k0 : (6 * d * D) ^ 2 = d * (36 * (D ^ 2 * d)) := by ring
  have k1 : 72 * d * (C.lines.card : ℝ) ^ 2 = d * (36 * (2 * (C.lines.card : ℝ) ^ 2)) := by ring
  have key : d * (36 * (D ^ 2 * d)) ≤ d * (36 * (2 * (C.lines.card : ℝ) ^ 2)) := by
    linarith only [hsq, hGb', k0, k1]
  have k2 := le_of_mul_le_mul_left key hd0
  have k3 : D ^ 2 * d ≤ 2 * (C.lines.card : ℝ) ^ 2 := by linarith only [k2]
  rw [hD] at k3
  exact k3

/-- **Section–square rate, all N ≥ 1:** `2^N (|L| − 2 deg)² ≤ 2 |L|²` for the elliptic quadric
Q⁻(2N+1,2) on N+1 qubits. -/
theorem QMs_rate {N : ℕ} (hN : 1 ≤ N) :
    (((configX (QMs N) zero_notin_QMs).lines.card : ℝ)
      - 2 * (configX (QMs N) zero_notin_QMs).deg) ^ 2 * 2 ^ N
      ≤ 2 * ((configX (QMs N) zero_notin_QMs).lines.card : ℝ) ^ 2 := by
  rcases (show N = 1 ∨ N = 2 ∨ 3 ≤ N by omega) with rfl | rfl | h3
  · obtain ⟨hL, -⟩ := lines_QMs_eq (N := 1) (by norm_num) 0 1 (by norm_num) (by norm_num)
    have h := deg_le_half (configX (QMs 1) zero_notin_QMs)
    generalize (configX (QMs 1) zero_notin_QMs).lines.card = Lc at hL h ⊢
    generalize (configX (QMs 1) zero_notin_QMs).deg = Dc at h ⊢
    subst hL
    have : Dc = 0 := by omega
    subst this; norm_num
  · obtain ⟨hL, -⟩ := lines_QMs_eq (N := 2) (by norm_num) 45 6 (by norm_num) (by norm_num)
    have h := deg_le_half (configX (QMs 2) zero_notin_QMs)
    have h9 := QMs2_ge
    generalize (configX (QMs 2) zero_notin_QMs).lines.card = Lc at hL h ⊢
    subst hL
    generalize (configX (QMs 2) zero_notin_QMs).deg = Dc at h h9 ⊢
    have hR : (9 : ℝ) ≤ Dc := by exact_mod_cast h9
    have hR2 : 2 * (Dc : ℝ) ≤ 45 := by exact_mod_cast h
    generalize (Dc : ℝ) = D at hR hR2 ⊢
    norm_num
    nlinarith
  · exact QMs_rate_ge3 h3

/-- **The elliptic quadric meets the full-space floor.** For every N ≥ 1, every assignment of
Q⁻(2N+1,2) on n = N+1 qubits violates at least a fraction `1/2 − 1/√(2^n)` of its lines — the same
bound as `Spectral.W_lower` for the whole symplectic space on n qubits. -/
theorem QMs_ratio {N : ℕ} (hN : 1 ≤ N) (hL0 : 0 < (configX (QMs N) zero_notin_QMs).lines.card) :
    (1 : ℝ) / 2 - 1 / Real.sqrt (2 ^ (N + 1))
      ≤ ((configX (QMs N) zero_notin_QMs).deg : ℝ) / (configX (QMs N) zero_notin_QMs).lines.card := by
  have h := QMs_rate hN
  set L : ℝ := ((configX (QMs N) zero_notin_QMs).lines.card : ℝ) with hLd
  set V : ℝ := ((configX (QMs N) zero_notin_QMs).deg : ℝ) with hVd
  have hLp : 0 < L := by rw [hLd]; exact_mod_cast hL0
  have hhalf : 2 * V ≤ L := by rw [hLd, hVd]; exact_mod_cast deg_le_half _
  set r : ℝ := Real.sqrt (2 ^ (N + 1)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrr : r ^ 2 = 2 * 2 ^ N := by rw [hr, Real.sq_sqrt (by positivity)]; ring
  -- (L − 2V) r ≤ 2L
  have hD0 : 0 ≤ L - 2 * V := by linarith
  have hsq : ((L - 2 * V) * r) ^ 2 ≤ (2 * L) ^ 2 := by
    rw [mul_pow, hrr]; nlinarith
  have hlin : (L - 2 * V) * r ≤ 2 * L := by
    by_contra hc; push Not at hc
    have : (2 * L) ^ 2 < ((L - 2 * V) * r) ^ 2 := by
      have h0 : 0 ≤ 2 * L := by linarith
      nlinarith
    linarith
  rw [show (1 : ℝ) / 2 - 1 / r = (r - 2) / (2 * r) by field_simp,
    div_le_div_iff₀ (by positivity) hLp]
  nlinarith [hlin]

end PauliCtx.SectionSquare
