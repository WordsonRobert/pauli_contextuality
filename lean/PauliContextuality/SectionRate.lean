/-
SectionRate.lean — the sharp all-N consequence of the section–square law:
  deg Q⁻(2N+1,2) / |L| ≥ 1/2 − 1/√(2^{N+1})    (N ≥ 1),
the same floor that the spectral bound gives for the full symplectic space W(2N+1,2) on N+1 qubits.
The constant 1 is the best the section–square inequality can give: the relaxation optimum, computed in
closed form below (case A), approaches it.
-/
import PauliContextuality.SectionReal
import PauliContextuality.SectionCount
import PauliContextuality.SectionBounds

open Matrix

namespace PauliCtx.SectionRate

/-- the exact case: `h(s) = α s³ + β s` with `α < 0` satisfies `27 (−α) h(s)² ≤ 4 β³`
whenever `−α s² ≤ 4β/3`. -/
theorem caseA (al be s : ℝ) (hal : al < 0) (hs : 0 ≤ s) (hw : -al * s ^ 2 ≤ 4 * be / 3) :
    (al * s ^ 3 + be * s) ^ 2 * (-27 * al) ≤ 4 * be ^ 3 := by
  set w := -al * s ^ 2 with hwdef
  have hw0 : 0 ≤ w := by rw [hwdef]; nlinarith [sq_nonneg s]
  have key : (al * s ^ 3 + be * s) ^ 2 * (-27 * al) = 27 * w * (be - w) ^ 2 := by
    rw [hwdef]; ring
  rw [key]
  have h43 : 0 ≤ 4 * be - 3 * w := by linarith
  nlinarith [mul_nonneg (sq_nonneg (be - 3 * w)) h43]

/-- the remaining cases, with crude coefficient bounds. -/
theorem caseBC (al be ga ka s Y q : ℝ) (hq : 0 ≤ q) (hY : 0 ≤ Y)
    (hal1 : al ≤ -1 / 2) (hal2 : -4 / 5 ≤ al) (hbe1 : 3 / 2 * q ^ 2 ≤ be) (hbe2 : be ≤ 3 * q ^ 2)
    (hga1 : 3 / 2 ≤ ga) (hga2 : ga ≤ 12 / 5) (hka1 : 0 ≤ ka) (hka2 : ka ≤ 1)
    (hcon : Y ^ 2 + s ^ 2 / 2 ≤ q ^ 2) (hnot : ¬ (0 ≤ s ∧ ka * Y ≤ ga * s)) :
    al * s ^ 3 + be * s - ga * s * Y ^ 2 + ka * Y ^ 3 ≤ 2 * q ^ 3 := by
  have hYq : Y ≤ q := by nlinarith [sq_nonneg s]
  have hY3 : Y ^ 3 ≤ q * Y ^ 2 := by nlinarith [sq_nonneg Y]
  have hkaY : ka * Y ^ 3 ≤ q * Y ^ 2 := by nlinarith [pow_nonneg hY 3]
  rcases le_or_gt 0 s with hs | hs
  · -- case B: s ≥ 0 and γ s < κ Y, hence 3 s ≤ 2 Y
    have hB : ga * s < ka * Y := by
      by_contra h; exact hnot ⟨hs, by linarith⟩
    have h3s : 3 * s ≤ 2 * Y := by nlinarith
    have hs2 : 11 * s ^ 2 ≤ 4 * q ^ 2 := by nlinarith
    have hsq : s ≤ 61 / 100 * q := by nlinarith [sq_nonneg (s + 61 / 100 * q)]
    have e1 : al * s ^ 3 ≤ -1 / 2 * s ^ 3 := by nlinarith [pow_nonneg hs 3]
    have e2 : be * s ≤ 3 * q ^ 2 * s := by nlinarith
    have e3 : -(ga * s * Y ^ 2) ≤ -(3 / 2 * s * Y ^ 2) := by nlinarith [mul_nonneg hs (sq_nonneg Y)]
    have hq15 : 0 ≤ q - 3 / 2 * s := by linarith
    have e4 : (q - 3 / 2 * s) * Y ^ 2 ≤ (q - 3 / 2 * s) * (q ^ 2 - s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq15
    nlinarith [mul_nonneg (mul_nonneg hs hs) hq15, mul_nonneg hs (sq_nonneg (s - q)),
      mul_nonneg hq (sq_nonneg s), mul_nonneg hs (sq_nonneg q)]
  · -- case C: s < 0
    set u := -s with hu
    have hu0 : 0 < u := by linarith
    have e1 : al * s ^ 3 ≤ 4 / 5 * u ^ 3 := by
      have : al * s ^ 3 = (-al) * u ^ 3 := by rw [hu]; ring
      rw [this]; nlinarith [pow_pos hu0 3]
    have e2 : be * s ≤ -(3 / 2 * q ^ 2 * u) := by
      have : be * s = -(be * u) := by rw [hu]; ring
      rw [this]; nlinarith
    have e3 : -(ga * s * Y ^ 2) ≤ 12 / 5 * u * Y ^ 2 := by
      have : -(ga * s * Y ^ 2) = ga * u * Y ^ 2 := by rw [hu]; ring
      rw [this]; nlinarith [mul_nonneg hu0.le (sq_nonneg Y)]
    have hcon' : Y ^ 2 ≤ q ^ 2 - u ^ 2 / 2 := by rw [hu]; nlinarith
    have e4 : (12 / 5 * u + q) * Y ^ 2 ≤ (12 / 5 * u + q) * (q ^ 2 - u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hcon' (by positivity)
    nlinarith [mul_nonneg hq (sq_nonneg (u - 9 / 10 * q)), pow_pos hu0 3]


set_option maxHeartbeats 2000000 in
/-- the two-variable cubic of the section–square law at size `d = m + 2`: whenever it is nonnegative,
its square is at most `72 d L²`. -/
theorem Gbound (m s Y q c : ℝ) (hm : 6 ≤ m) (hq : 0 ≤ q) (hQ : q ^ 2 = (m + 2) * ((m + 2) ^ 2 - 1))
    (hc : c = 3 / 2 * (m + 2) ^ 2 * (m + 1)) (hY : 0 ≤ Y)
    (hP : 0 ≤ 2 * (q ^ 2 - m / (m - 1) * Y ^ 2) - s ^ 2 * (m + 2) / m)
    (hG : 0 ≤ (-1 / 2 - 3 / (2 * m) - 1 / m ^ 2) * s ^ 3 + (3 / 2 * q ^ 2 + c) * s
      - (3 / 2 + 3 / m) * m / (m - 1) * s * Y ^ 2 + (m - 2) * m / (m - 1) ^ 2 * Y ^ 3) :
    ((-1 / 2 - 3 / (2 * m) - 1 / m ^ 2) * s ^ 3 + (3 / 2 * q ^ 2 + c) * s
      - (3 / 2 + 3 / m) * m / (m - 1) * s * Y ^ 2 + (m - 2) * m / (m - 1) ^ 2 * Y ^ 3) ^ 2
      ≤ 72 * (m + 2) * (((m + 2) ^ 2 - 1) * (2 * (m + 2) + 1) * m / 6) ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  set al := -1 / 2 - 3 / (2 * m) - 1 / m ^ 2 with hal
  set be := 3 / 2 * q ^ 2 + c with hbe
  set ga := (3 / 2 + 3 / m) * m / (m - 1) with hga
  set ka := (m - 2) * m / (m - 1) ^ 2 with hka
  set L := ((m + 2) ^ 2 - 1) * (2 * (m + 2) + 1) * m / 6 with hL
  set G := al * s ^ 3 + be * s - ga * s * Y ^ 2 + ka * Y ^ 3 with hGdef
  clear_value G L al be ga ka
  -- coefficient facts
  have hA : m ^ 2 * al = -((m + 1) * (m + 2) / 2) := by rw [hal]; field_simp; ring
  have hal1 : al ≤ -1 / 2 := by
    have : 0 ≤ 3 / (2 * m) + 1 / m ^ 2 := by positivity
    rw [hal]; linarith
  have hal2 : -4 / 5 ≤ al := by
    have h1 : 3 / (2 * m) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / m ^ 2 ≤ 1 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [hal]; linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcq : c ≤ 3 / 2 * q ^ 2 := by rw [hc, hQ]; nlinarith
  have hbe1 : 3 / 2 * q ^ 2 ≤ be := by rw [hbe]; linarith
  have hbe2 : be ≤ 3 * q ^ 2 := by rw [hbe]; linarith
  have hgaE : ga = (3 / 2 * m + 3) / (m - 1) := by rw [hga]; field_simp
  have hga1 : 3 / 2 ≤ ga := by rw [hgaE, le_div_iff₀ hm1]; linarith
  have hga2 : ga ≤ 12 / 5 := by rw [hgaE, div_le_iff₀ hm1]; linarith
  have hka1 : 0 ≤ ka := by rw [hka]; apply div_nonneg; nlinarith; positivity
  have hka2 : ka ≤ 1 := by rw [hka, div_le_iff₀ (by positivity)]; nlinarith
  -- the constraint
  have hmm1 : 1 ≤ m / (m - 1) := by rw [le_div_iff₀ hm1]; linarith
  have hmm2 : 1 ≤ (m + 2) / m := by rw [le_div_iff₀ hm0]; linarith
  have e0 : s ^ 2 * (m + 2) / m = s ^ 2 * ((m + 2) / m) := by ring
  rw [e0] at hP
  have h0 : 0 ≤ m / (m - 1) * Y ^ 2 := by positivity
  have hP' : s ^ 2 * ((m + 2) / m) ≤ 2 * q ^ 2 := by linarith
  have hY1 : Y ^ 2 ≤ m / (m - 1) * Y ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmm1 (sq_nonneg Y); linarith
  have hs1 : s ^ 2 ≤ s ^ 2 * ((m + 2) / m) := by
    have := mul_le_mul_of_nonneg_left hmm2 (sq_nonneg s); linarith
  have hcon : Y ^ 2 + s ^ 2 / 2 ≤ q ^ 2 := by linarith
  -- polynomial facts
  have hQ3 : 4 * (q ^ 2) ^ 3 ≤ 72 * (m + 2) * L ^ 2 := by
    rw [hQ, hL]
    have e : 72 * (m + 2) * (((m + 2) ^ 2 - 1) * (2 * (m + 2) + 1) * m / 6) ^ 2
        - 4 * ((m + 2) * ((m + 2) ^ 2 - 1)) ^ 3
        = 2 * (m + 1) ^ 2 * (m + 2) * (m + 3) ^ 2 * (2 * m ^ 4 + 4 * m ^ 3 - 21 * m ^ 2 - 56 * m - 24) := by
      ring
    have hq4 : 0 ≤ 2 * m ^ 4 + 4 * m ^ 3 - 21 * m ^ 2 - 56 * m - 24 := by
      obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ m = t + 6 := ⟨m - 6, by linarith, by ring⟩
      have : 2 * (t + 6) ^ 4 + 4 * (t + 6) ^ 3 - 21 * (t + 6) ^ 2 - 56 * (t + 6) - 24
          = 2 * t ^ 4 + 52 * t ^ 3 + 483 * t ^ 2 + 1852 * t + 2340 := by ring
      rw [this]; positivity
    have : 0 ≤ 2 * (m + 1) ^ 2 * (m + 2) * (m + 3) ^ 2
        * (2 * m ^ 4 + 4 * m ^ 3 - 21 * m ^ 2 - 56 * m - 24) := by positivity
    linarith
  by_cases hcase : 0 ≤ s ∧ ka * Y ≤ ga * s
  · obtain ⟨hs, hk⟩ := hcase
    have hGh : G ≤ al * s ^ 3 + be * s := by
      have h1 : Y ^ 2 * (ka * Y - ga * s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Y) (sub_nonpos.2 hk)
      have h2 : G = al * s ^ 3 + be * s + Y ^ 2 * (ka * Y - ga * s) := by rw [hGdef]; ring
      linarith only [h1, h2]
    have hs2 : s ^ 2 * (m + 2) ≤ 2 * q ^ 2 * m := by
      have h1 := mul_le_mul_of_nonneg_right hP' hm0.le
      have e : s ^ 2 * ((m + 2) / m) * m = s ^ 2 * (m + 2) := by field_simp
      linarith only [h1, e]
    have hw : -al * s ^ 2 ≤ 4 * be / 3 := by
      -- m² (−α) s² (m+2) ≤ (m² + 3/2 m + 1) · 2 q² m ≤ (4β/3) m² (m+2)
      have hP3 : ((m + 1) * (m + 2) / 2) * (2 * q ^ 2 * m) ≤ 4 * be / 3 * m ^ 2 * (m + 2) := by
        rw [hbe, hc, hQ]
        have e : 4 * (3 / 2 * ((m + 2) * ((m + 2) ^ 2 - 1)) + 3 / 2 * (m + 2) ^ 2 * (m + 1)) / 3
            * m ^ 2 * (m + 2) - ((m + 1) * (m + 2) / 2) * (2 * ((m + 2) * ((m + 2) ^ 2 - 1)) * m)
            = 3 * m * (m + 1) * (m + 2) ^ 2 * (m ^ 2 + 2 * m - 1) := by ring
        have : 0 ≤ 3 * m * (m + 1) * (m + 2) ^ 2 * (m ^ 2 + 2 * m - 1) := by
          have : 0 ≤ m ^ 2 + 2 * m - 1 := by nlinarith
          positivity
        linarith
      have h1 : m ^ 2 * (-al) * (s ^ 2 * (m + 2)) ≤ ((m + 1) * (m + 2) / 2) * (2 * q ^ 2 * m) := by
        have : m ^ 2 * (-al) = (m + 1) * (m + 2) / 2 := by linarith
        rw [this]; exact mul_le_mul_of_nonneg_left hs2 (by positivity)
      have h2 : m ^ 2 * (m + 2) * (-al * s ^ 2) ≤ m ^ 2 * (m + 2) * (4 * be / 3) := by nlinarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    have hcA := caseA al be s (by linarith) hs hw
    have hP1 : 4 * be ^ 3 * m ^ 2 ≤ 72 * (m + 2) * L ^ 2 * (27 * ((m + 1) * (m + 2) / 2)) := by
      rw [hbe, hc, hQ, hL]
      have e : 72 * (m + 2) * (((m + 2) ^ 2 - 1) * (2 * (m + 2) + 1) * m / 6) ^ 2
          * (27 * ((m + 1) * (m + 2) / 2))
          - 4 * (3 / 2 * ((m + 2) * ((m + 2) ^ 2 - 1)) + 3 / 2 * (m + 2) ^ 2 * (m + 1)) ^ 3 * m ^ 2
          = 27 * m ^ 2 * (m + 1) ^ 3 * (m + 2) ^ 2 * (2 * m + 5) ^ 2 * (3 * m + 8) / 2 := by ring
      have : 0 ≤ 27 * m ^ 2 * (m + 1) ^ 3 * (m + 2) ^ 2 * (2 * m + 5) ^ 2 * (3 * m + 8) / 2 := by
        positivity
      linarith
    -- combine: h² · 27(−α) m² ≤ 4β³ m² ≤ 72 d L² · 27 (m² + …)
    have hh : (al * s ^ 3 + be * s) ^ 2 ≤ 72 * (m + 2) * L ^ 2 := by
      have hpos : 0 < 27 * ((m + 1) * (m + 2) / 2) := by positivity
      have h1 : (al * s ^ 3 + be * s) ^ 2 * (27 * ((m + 1) * (m + 2) / 2))
          ≤ 72 * (m + 2) * L ^ 2 * (27 * ((m + 1) * (m + 2) / 2)) := by
        have : (al * s ^ 3 + be * s) ^ 2 * (27 * ((m + 1) * (m + 2) / 2))
            = (al * s ^ 3 + be * s) ^ 2 * (-27 * al) * m ^ 2 := by
          have : (m + 1) * (m + 2) / 2 = -(m ^ 2 * al) := by linarith
          rw [this]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hcA (sq_nonneg m)]
      exact le_of_mul_le_mul_right h1 hpos
    have hG0 : 0 ≤ G := hG
    nlinarith [mul_le_mul hGh hGh hG0 (by linarith)]
  · have hb := caseBC al be ga ka s Y q hq hY hal1 hal2 hbe1 hbe2 hga1 hga2 hka1 hka2 hcon hcase
    have hG0 : 0 ≤ G := hG
    have hb' : G ≤ 2 * q ^ 3 := by rw [hGdef]; exact hb
    have : G ^ 2 ≤ (2 * q ^ 3) ^ 2 := pow_le_pow_left₀ hG0 hb' 2
    nlinarith


/-- the output of the two-coordinate reduction, in the variables of `Gbound`. -/
theorem Gform (m Q c x y a T Y S3 : ℝ) (hm : 6 ≤ m) (hY : 0 ≤ Y) (h1 : m * a = -(x + y))
    (h2 : T + m * a ^ 2 = Q - x ^ 2 - y ^ 2) (h3 : m * Y ^ 2 = (m - 1) * T)
    (h4 : (m - 1) * (S3 - x ^ 3 - y ^ 3 - 3 * a * T - m * a ^ 3) ≤ (m - 2) * T * Y) :
    S3 + c * (x + y) ≤ (-1 / 2 - 3 / (2 * m) - 1 / m ^ 2) * (x + y) ^ 3 + (3 / 2 * Q + c) * (x + y)
      - (3 / 2 + 3 / m) * m / (m - 1) * (x + y) * Y ^ 2 + (m - 2) * m / (m - 1) ^ 2 * Y ^ 3 ∧
    0 ≤ 2 * (Q - m / (m - 1) * Y ^ 2) - (x + y) ^ 2 * (m + 2) / m := by
  have hm0 : m ≠ 0 := by intro h; linarith
  have hm1 : m - 1 ≠ 0 := by intro h; linarith
  have hm1p : 0 < m - 1 := by linarith
  have ha : a = -(x + y) / m := by field_simp; linarith
  have hT : T = m * Y ^ 2 / (m - 1) := by field_simp; linarith
  subst ha hT
  constructor
  · have hS : S3 ≤ x ^ 3 + y ^ 3 + 3 * (-(x + y) / m) * (m * Y ^ 2 / (m - 1)) + m * (-(x + y) / m) ^ 3
        + (m - 2) / (m - 1) * (m * Y ^ 2 / (m - 1)) * Y := by
      obtain ⟨R, hR⟩ : ∃ R, R = x ^ 3 + y ^ 3 + 3 * (-(x + y) / m) * (m * Y ^ 2 / (m - 1))
          + m * (-(x + y) / m) ^ 3 := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K, K = (m - 2) * (m * Y ^ 2 / (m - 1)) * Y := ⟨_, rfl⟩
      have e1 : (m - 1) * (S3 - x ^ 3 - y ^ 3 - 3 * (-(x + y) / m) * (m * Y ^ 2 / (m - 1))
          - m * (-(x + y) / m) ^ 3) = (S3 - R) * (m - 1) := by rw [hR]; ring
      rw [e1, ← hK] at h4
      have h5 : S3 - R ≤ K / (m - 1) := by rw [le_div_iff₀ hm1p]; exact h4
      have e2 : (m - 2) / (m - 1) * (m * Y ^ 2 / (m - 1)) * Y = K / (m - 1) := by rw [hK]; ring
      rw [e2, ← hR]
      linarith
    have hE : x ^ 3 + y ^ 3 + 3 * (-(x + y) / m) * (m * Y ^ 2 / (m - 1)) + m * (-(x + y) / m) ^ 3
        + (m - 2) / (m - 1) * (m * Y ^ 2 / (m - 1)) * Y + c * (x + y)
        - ((-1 / 2 - 3 / (2 * m) - 1 / m ^ 2) * (x + y) ^ 3 + (3 / 2 * Q + c) * (x + y)
          - (3 / 2 + 3 / m) * m / (m - 1) * (x + y) * Y ^ 2 + (m - 2) * m / (m - 1) ^ 2 * Y ^ 3)
        = 3 / 2 * (x + y) * ((m * Y ^ 2 / (m - 1) + m * (-(x + y) / m) ^ 2) - (Q - x ^ 2 - y ^ 2)) := by
      field_simp; ring
    have h0 : (m * Y ^ 2 / (m - 1) + m * (-(x + y) / m) ^ 2) - (Q - x ^ 2 - y ^ 2) = 0 := by linarith
    rw [h0, mul_zero] at hE
    linarith
  · have e : 2 * (Q - m / (m - 1) * Y ^ 2) - (x + y) ^ 2 * (m + 2) / m
        = (x - y) ^ 2 + 2 * ((Q - x ^ 2 - y ^ 2) - (m * Y ^ 2 / (m - 1) + m * (-(x + y) / m) ^ 2)) := by
      field_simp; ring
    rw [e]
    have h0 : (Q - x ^ 2 - y ^ 2) - (m * Y ^ 2 / (m - 1) + m * (-(x + y) / m) ^ 2) = 0 := by linarith
    rw [h0]; nlinarith [sq_nonneg (x - y)]

end PauliCtx.SectionRate
