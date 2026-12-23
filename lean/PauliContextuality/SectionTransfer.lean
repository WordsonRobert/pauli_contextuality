/-
SectionTransfer.lean — TR-5 transfer of the section–square bounds to the symplectic polar spaces:
  W(2N+1,2) ⊇ Q⁻(2N+1,2), so deg W / |L(W)| ≥ deg Q⁻ / |L(Q⁻)|  (`rho_max`).
-/
import PauliContextuality.SectionBounds
import PauliContextuality.GeoBounds

namespace PauliCtx.SectionSquare

open Spectral Config

theorem QMs_sub_W (N : ℕ) : QMs N ⊆ Wpts (N + 1) := by
  intro p hp; rw [mem_Wpts]; exact (Finset.mem_filter.1 hp).2.1

theorem W_transfer (N : ℕ) :
    (W (N + 1)).lines.card * (configX (QMs N) zero_notin_QMs).deg
      ≤ (configX (QMs N) zero_notin_QMs).lines.card * (W (N + 1)).deg := by
  have hsub := configX_lines_mono zero_notin_QMs (zero_not_mem_W (N + 1)) (QMs_sub_W N)
  have h := rho_max _ hsub
  have hdeg := deg_sub_configX zero_notin_QMs (zero_not_mem_W (N + 1)) (QMs_sub_W N)
  change (W (N + 1)).lines.card * ((W (N + 1)).sub _ hsub).deg ≤ _ at h
  rw [show ((W (N + 1)).sub _ hsub).deg = (configX (QMs N) zero_notin_QMs).deg from hdeg] at h
  exact h

theorem W_transfer' (N n : ℕ) (hn : n = N + 1) :
    (W n).lines.card * (configX (QMs N) zero_notin_QMs).deg
      ≤ (configX (QMs N) zero_notin_QMs).lines.card * (W n).deg := by
  subst hn; exact W_transfer N


/-- deg W(5,2) ≥ 63, transferred from deg Q⁻(5,2) ≥ 9. -/
theorem W5_ge_sq : 63 ≤ (W 3).deg := by
  have h := W_transfer' 2 3 rfl
  have hq := QMs2_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 2) (by norm_num) 45 6 (by norm_num) (by norm_num)
  have hW : (W 3).lines.card = 315 := by
    have h12 := lines_W 3 (by norm_num)
    have e : (4 ^ 3 - 1) * (4 ^ 3 - 4) = 12 * 315 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 2) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 2) zero_notin_QMs).lines.card = b at h hL
  generalize (W 3).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(7,2) ≥ 1455, transferred from deg Q⁻(7,2) ≥ 291. -/
theorem W7_ge_sq : 1455 ≤ (W 4).deg := by
  have h := W_transfer' 3 4 rfl
  have hq := QMs3_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 3) (by norm_num) 1071 28 (by norm_num) (by norm_num)
  have hW : (W 4).lines.card = 5355 := by
    have h12 := lines_W 4 (by norm_num)
    have e : (4 ^ 4 - 1) * (4 ^ 4 - 4) = 12 * 5355 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 3) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 3) zero_notin_QMs).lines.card = b at h hL
  generalize (W 4).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(9,2) ≥ 28791, transferred from deg Q⁻(9,2) ≥ 6501. -/
theorem W9_ge_sq : 28791 ≤ (W 5).deg := by
  have h := W_transfer' 4 5 rfl
  have hq := QMs4_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 4) (by norm_num) 19635 120 (by norm_num) (by norm_num)
  have hW : (W 5).lines.card = 86955 := by
    have h12 := lines_W 5 (by norm_num)
    have e : (4 ^ 5 - 1) * (4 ^ 5 - 4) = 12 * 86955 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 4) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 4) zero_notin_QMs).lines.card = b at h hL
  generalize (W 5).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(11,2) ≥ 527621, transferred from deg Q⁻(11,2) ≥ 125624. -/
theorem W11_ge_sq : 527621 ≤ (W 6).deg := by
  have h := W_transfer' 5 6 rfl
  have hq := QMs5_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 5) (by norm_num) 332475 496 (by norm_num) (by norm_num)
  have hW : (W 6).lines.card = 1396395 := by
    have h12 := lines_W 6 (by norm_num)
    have e : (4 ^ 6 - 1) * (4 ^ 6 - 4) = 12 * 1396395 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 5) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 5) zero_notin_QMs).lines.card = b at h hL
  generalize (W 6).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(13,2) ≥ 9227612, transferred from deg Q⁻(13,2) ≥ 2252409. -/
theorem W13_ge_sq : 9227612 ≤ (W 7).deg := by
  have h := W_transfer' 6 7 rfl
  have hq := QMs6_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 6) (by norm_num) 5458635 2016 (by norm_num) (by norm_num)
  have hW : (W 7).lines.card = 22362795 := by
    have h12 := lines_W 7 (by norm_num)
    have e : (4 ^ 7 - 1) * (4 ^ 7 - 4) = 12 * 22362795 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 6) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 6) zero_notin_QMs).lines.card = b at h hL
  generalize (W 7).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(15,2) ≥ 156705495, transferred from deg Q⁻(15,2) ≥ 38715475. -/
theorem W15_ge_sq : 156705495 ≤ (W 8).deg := by
  have h := W_transfer' 7 8 rfl
  have hq := QMs7_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 7) (by norm_num) 88419051 8128 (by norm_num) (by norm_num)
  have hW : (W 8).lines.card = 357886635 := by
    have h12 := lines_W 8 (by norm_num)
    have e : (4 ^ 8 - 1) * (4 ^ 8 - 4) = 12 * 357886635 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 7) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 7) zero_notin_QMs).lines.card = b at h hL
  generalize (W 8).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(17,2) ≥ 2610917049, transferred from deg Q⁻(17,2) ≥ 648897192. -/
theorem W17_ge_sq : 2610917049 ≤ (W 9).deg := by
  have h := W_transfer' 8 9 rfl
  have hq := QMs8_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 8) (by norm_num) 1423223595 32640 (by norm_num) (by norm_num)
  have hW : (W 9).lines.card = 5726513835 := by
    have h12 := lines_W 9 (by norm_num)
    have e : (4 ^ 9 - 1) * (4 ^ 9 - 4) = 12 * 5726513835 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 8) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 8) zero_notin_QMs).lines.card = b at h hL
  generalize (W 9).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(19,2) ≥ 42953654613, transferred from deg Q⁻(19,2) ≥ 10706922704. -/
theorem W19_ge_sq : 42953654613 ≤ (W 10).deg := by
  have h := W_transfer' 9 10 rfl
  have hq := QMs9_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 9) (by norm_num) 22839208875 130816 (by norm_num) (by norm_num)
  have hW : (W 10).lines.card = 91625532075 := by
    have h12 := lines_W 10 (by norm_num)
    have e : (4 ^ 10 - 1) * (4 ^ 10 - 4) = 12 * 91625532075 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 9) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 9) zero_notin_QMs).lines.card = b at h hL
  generalize (W 10).lines.card = c at h hW
  subst hL hW
  omega

/-- deg W(21,2) ≥ 700635949014, transferred from deg Q⁻(21,2) ≥ 174902281361. -/
theorem W21_ge_sq : 700635949014 ≤ (W 11).deg := by
  have h := W_transfer' 10 11 rfl
  have hq := QMs10_ge
  obtain ⟨hL, -⟩ := lines_QMs_eq (N := 10) (by norm_num) 365966306475 523776 (by norm_num) (by norm_num)
  have hW : (W 11).lines.card = 1466013756075 := by
    have h12 := lines_W 11 (by norm_num)
    have e : (4 ^ 11 - 1) * (4 ^ 11 - 4) = 12 * 1466013756075 := by norm_num
    rw [e] at h12
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12
  generalize (configX (QMs 10) zero_notin_QMs).deg = a at h hq
  generalize (configX (QMs 10) zero_notin_QMs).lines.card = b at h hL
  generalize (W 11).lines.card = c at h hW
  subst hL hW
  omega

end PauliCtx.SectionSquare
