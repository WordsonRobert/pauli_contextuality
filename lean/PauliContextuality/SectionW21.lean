/-
SectionW21.lean — the missing upper entry of the paper's table for N = 11:
deg W(21,2) ≤ 711394948848, from the product witness τ₄·τ₄·τ₃ (`Tensor.tau_mul`, `tau3`, `tau4`),
the same way `Chain.W19_le` gives N = 10.  With the lower bound `SectionTransfer.W21_ge_sq`,
  700635949014 ≤ deg W(21,2) ≤ 711394948848,   ρ₁₁ ∈ [0.47792, 0.48527].
-/
import PauliContextuality.Chain

namespace PauliCtx.Spectral

open Config

/-- **N = 11 (4+4+3).** deg W(21,2) ≤ 711394948848. -/
theorem W21_le : (W 11).deg ≤ 711394948848 := by
  set w := witnessAssign 3 (fun _ => true) witnessW5
  set u := arrAssign (N := 4) arrW7
  have h8 := tau_mul u u witW7_zero witW7_zero
  have h11 := tau_mul (sjoin u u) w (sjoin_zero witW7_zero witW7_zero) witW5_zero
  rw [h8, tau4, tau3] at h11
  have h := deg_W_le_tau (N := 4 + 4 + 3) (sjoin (sjoin u u) w)
  rw [h11, lines_W_int (4 + 4 + 3) (by norm_num) 1466013756075 (by decide)] at h
  change (W (4 + 4 + 3)).deg ≤ _
  generalize (W (4 + 4 + 3)).deg = D at h ⊢
  norm_num at h
  omega

end PauliCtx.Spectral
