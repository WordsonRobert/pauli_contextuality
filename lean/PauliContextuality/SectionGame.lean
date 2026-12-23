/-
SectionGame.lean — a direct application of the section–square rate: the line/point game of the
elliptic quadric Q⁻(2N+1,2) on N+1 qubits.

  * `QMs_lines_pos`     : Q⁻(2N+1,2) has lines for N ≥ 2.
  * `QMs_value_le`      : ω_c(G_{Q⁻}) ≤ 5/6 + 1/(3·√(2^{N+1})), while the EPR/Pauli strategy
                          (`Spectral.quantum_win`) wins with probability 1;
  * `QMs_value_ge`      : ω_c(G_{Q⁻}) ≥ 5/6;
  * `QMs_rho_tendsto`   : deg Q⁻(2N+1,2)/|L| → 1/2;
  * `QMs_value_tendsto` : ω_c(G_{Q⁻}) → 5/6.
The spectral method alone gives the weaker 5/6 + √2/(3·√(2^{N+1})) for Q⁻.
-/
import PauliContextuality.SectionRateMain
import PauliContextuality.Game

open Matrix Filter Topology

namespace PauliCtx.SectionSquare

open Spectral Config

theorem QMs_lines_pos {N : ℕ} (hN : 2 ≤ N) : 0 < (configX (QMs N) zero_notin_QMs).lines.card := by
  have h := lines_QMs (N := N) (by omega)
  have h16 : 16 ≤ 4 ^ N := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have : 0 < (4 ^ N - 1) * (4 ^ N - 4) := Nat.mul_pos (by omega) (by omega)
  omega

/-- **Game application.** The classical value of the line/point game of Q⁻(2N+1,2) is at most
`5/6 + 1/(3√(2^{N+1}))`; the quantum (Pauli) strategy wins every round. -/
theorem QMs_value_le {N : ℕ} (hN : 2 ≤ N) :
    (classicalValue (configX (QMs N) zero_notin_QMs) : ℝ)
      ≤ 5 / 6 + 1 / (3 * Real.sqrt (2 ^ (N + 1))) := by
  have hL := QMs_lines_pos hN
  rw [classicalValue_eq _ hL]
  have h := QMs_ratio (N := N) (by omega) hL
  have hLp : (0 : ℝ) < (configX (QMs N) zero_notin_QMs).lines.card := by exact_mod_cast hL
  have hs : 0 < Real.sqrt (2 ^ (N + 1)) := Real.sqrt_pos.2 (by positivity)
  have e1 : 1 / (3 * Real.sqrt (2 ^ (N + 1))) = (1 / Real.sqrt (2 ^ (N + 1))) / 3 := by
    field_simp
  have e2 : ((configX (QMs N) zero_notin_QMs).deg : ℝ)
      / (3 * (configX (QMs N) zero_notin_QMs).lines.card)
      = (((configX (QMs N) zero_notin_QMs).deg : ℝ)
          / (configX (QMs N) zero_notin_QMs).lines.card) / 3 := by
    field_simp
  push_cast
  rw [e1, e2]
  linarith

theorem QMs_value_ge {N : ℕ} (hN : 2 ≤ N) :
    (5 : ℝ) / 6 ≤ classicalValue (configX (QMs N) zero_notin_QMs) := by
  have h := (Rat.cast_le (K := ℝ)).2 (classicalValue_ge _ (QMs_lines_pos hN))
  push_cast at h
  exact h

/-- deg Q⁻(2N+1,2)/|L| → 1/2. -/
theorem QMs_rho_tendsto :
    Tendsto (fun N => ((configX (QMs N) zero_notin_QMs).deg : ℝ)
      / (configX (QMs N) zero_notin_QMs).lines.card) atTop (𝓝 (1 / 2)) := by
  have hsq : Tendsto (fun N : ℕ => 1 / Real.sqrt (2 ^ (N + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.sqrt (2 ^ (N + 1))) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)
    refine h1.inv_tendsto_atTop.congr ?_
    intro N
    simp [one_div]
  have hlow : Tendsto (fun N : ℕ => (1 : ℝ) / 2 - 1 / Real.sqrt (2 ^ (N + 1))) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact QMs_ratio (by omega) (QMs_lines_pos hN)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hL : (0 : ℝ) < (configX (QMs N) zero_notin_QMs).lines.card := by
      exact_mod_cast QMs_lines_pos hN
    have h2 := deg_le_half (configX (QMs N) zero_notin_QMs)
    have h2' : 2 * ((configX (QMs N) zero_notin_QMs).deg : ℝ)
        ≤ (configX (QMs N) zero_notin_QMs).lines.card := by exact_mod_cast h2
    rw [div_le_iff₀ hL]
    linarith

/-- ω_c(G_{Q⁻}) → 5/6. -/
theorem QMs_value_tendsto :
    Tendsto (fun N => (classicalValue (configX (QMs N) zero_notin_QMs) : ℝ)) atTop (𝓝 (5 / 6)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (QMs_rho_tendsto.div_const 3)
  have e : (1 : ℝ) - 1 / 2 / 3 = 5 / 6 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [classicalValue_eq _ (QMs_lines_pos hN)]
  have hL : (0 : ℝ) < (configX (QMs N) zero_notin_QMs).lines.card := by
    exact_mod_cast QMs_lines_pos hN
  push_cast
  field_simp

end PauliCtx.SectionSquare
