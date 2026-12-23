/-
MagicAttain.lean — the 4-qubit maximal-magic value is attained (R33).
Max over 4-qubit states of Σ_{a ≠ 0} |⟨P_a⟩| is exactly 21 + 16√6 (stabiliser norm 22 + 16√6).
Upper bound: `stabnorm_W4_le` (MagicExact, from deg W(7,2) = 1575). Attainment: the sign matrix M of the
optimal W(7,2) witness satisfies (M + 3)(M² − 42M − 1095) = 0 (checked on its 256 Pauli coefficients), and
(M + 3)(M − l') ≠ 0 by its trace, so M has the eigenvalue l = 21 + 16√6; its eigenvector is the state.
-/
import PauliContextuality.MagicAttainCore

open Matrix Complex Finset

namespace PauliCtx.Spectral

variable {N : ℕ}

/-- **cubic ⇒ attained.** If the Pauli sum `M = Mg X g` satisfies `(M + 3)(M − l)(M − l') = 0` with `l' ≤ 0`,
some state has `Σ_{a∈X} |⟨P_a⟩| ≥ l‖v‖²`. -/
theorem attain_of_cubic (X : Finset (V N)) (h0 : (0 : V N) ∉ X) (g : V N → ℤ) (hg : IsPM g)
    (l l' : ℝ) (hl' : l' ≤ 0) (hX : 0 < X.card)
    (hP : Mg X g * (Mg X g * Mg X g) = ((l + l' - 3 : ℝ) : ℂ) • (Mg X g * Mg X g)
      + ((3 * l + 3 * l' - l * l' : ℝ) : ℂ) • Mg X g + ((-3 * l * l' : ℝ) : ℂ) • (1 : Matrix (Bas N) (Bas N) ℂ)) :
    ∃ v : Bas N → ℂ, v ≠ 0 ∧ l * ∑ i, Complex.normSq (v i) ≤ ∑ a ∈ X, |ev v a| := by
  set M := Mg X g
  obtain ⟨v, hv0, hv⟩ := eigvec_of_cubic M (l : ℂ) (l' : ℂ) (by push_cast at hP; exact hP) (by
    rw [trace_sub, trace_add, trace_smul, trace_smul, trace_Mg_sq X g hg, trace_Mg X h0 g, trace_one]
    have hcard : (Fintype.card (Bas N) : ℂ) = 2 ^ N := by
      rw [show (Fintype.card (Bas N) : ℂ) = ((Fintype.card (Bas N) : ℕ) : ℝ) by push_cast; rfl, card_Bas]; push_cast; rfl
    rw [hcard]
    have hre : ((2 : ℂ) ^ N * X.card + (3 - (l' : ℂ)) • (0 : ℂ) - (3 * (l' : ℂ)) • (2 : ℂ) ^ N) =
        (((2 : ℝ) ^ N * (X.card - 3 * l') : ℝ) : ℂ) := by simp; ring
    rw [hre, Complex.ofReal_ne_zero]
    have : (0 : ℝ) < X.card := by exact_mod_cast hX
    exact (mul_pos (by positivity) (by linarith)).ne')
  exact ⟨v, hv0, stabnorm_ge_of_eig X g hg l v hv⟩

def H4tab : Array GZ := #[(255, 0), (50, 0), (-42, 0), (42, 0), (-42, 0), (42, 0), (50, 0), (-50, 0), (-50, 0), (-50, 0), (42, 0), (42, 0), (-42, 0), (-42, 0), (-50, 0), (-50, 0), (50, 0), (-42, 0), (42, 0), (50, 0), (-42, 0), (98, 0), (50, 0), (-42, 0), (-50, 0), (-42, 0), (42, 0), (-50, 0), (42, 0), (-50, 0), (-98, 0), (42, 0), (-50, 0), (-50, 0), (50, 0), (50, 0), (-42, 0), (-42, 0), (42, 0), (42, 0), (50, 0), (98, 0), (-98, 0), (-50, 0), (42, 0), (-42, 0), (42, 0), (-42, 0), (-50, 0), (-42, 0), (50, 0), (42, 0), (42, 0), (-50, 0), (-42, 0), (-98, 0), (-50, 0), (42, 0), (-50, 0), (42, 0), (42, 0), (50, 0), (42, 0), (-98, 0), (50, 0), (50, 0), (-42, 0), (-42, 0), (50, 0), (50, 0), (-42, 0), (-42, 0), (-50, 0), (-98, 0), (-42, 0), (42, 0), (-50, 0), (-98, 0), (-42, 0), (42, 0), (50, 0), (42, 0), (-42, 0), (50, 0), (-50, 0), (-42, 0), (42, 0), (98, 0), (-98, 0), (-42, 0), (42, 0), (50, 0), (-50, 0), (42, 0), (-42, 0), (-50, 0), (-98, 0), (-50, 0), (50, 0), (-50, 0), (50, 0), (-50, 0), (50, 0), (98, 0), (50, 0), (50, 0), (-50, 0), (-50, 0), (50, 0), (50, 0), (-50, 0), (-50, 0), (-50, 0), (42, 0), (98, 0), (42, 0), (50, 0), (-42, 0), (50, 0), (-42, 0), (50, 0), (42, 0), (-50, 0), (-42, 0), (-50, 0), (-42, 0), (-98, 0), (42, 0), (-50, 0), (50, 0), (42, 0), (-42, 0), (42, 0), (-42, 0), (-98, 0), (98, 0), (42, 0), (42, 0), (-50, 0), (-50, 0), (50, 0), (50, 0), (42, 0), (42, 0), (-50, 0), (42, 0), (42, 0), (-98, 0), (-42, 0), (-50, 0), (-50, 0), (42, 0), (-42, 0), (-98, 0), (50, 0), (42, 0), (50, 0), (42, 0), (42, 0), (-50, 0), (50, 0), (50, 0), (50, 0), (50, 0), (-42, 0), (-42, 0), (-42, 0), (-42, 0), (42, 0), (-42, 0), (-42, 0), (42, 0), (-98, 0), (-50, 0), (98, 0), (50, 0), (98, 0), (-42, 0), (-50, 0), (-42, 0), (-42, 0), (50, 0), (-42, 0), (50, 0), (42, 0), (-98, 0), (-42, 0), (-50, 0), (-50, 0), (42, 0), (50, 0), (-42, 0), (-50, 0), (-50, 0), (-42, 0), (-42, 0), (50, 0), (50, 0), (42, 0), (42, 0), (-42, 0), (42, 0), (-50, 0), (-98, 0), (42, 0), (-42, 0), (-98, 0), (-50, 0), (-98, 0), (42, 0), (42, 0), (-50, 0), (50, 0), (42, 0), (42, 0), (-50, 0), (-42, 0), (-50, 0), (-50, 0), (42, 0), (-42, 0), (-50, 0), (98, 0), (42, 0), (50, 0), (98, 0), (-50, 0), (50, 0), (-50, 0), (50, 0), (50, 0), (98, 0), (-42, 0), (-42, 0), (-42, 0), (-42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (50, 0), (-42, 0), (-50, 0), (42, 0), (-98, 0), (-42, 0), (-50, 0), (42, 0), (42, 0), (98, 0), (42, 0), (-50, 0), (42, 0), (-50, 0), (42, 0), (-50, 0)]

/-- the coefficient table of M² for the W(7,2) witness -/
def H4 (c : V 4) : GZ := H4tab.getD (lexKeyV c) 0

/-- the coefficient table of the W(7,2) witness sign matrix -/
def G4 : V 4 → GZ := coefOf (Wpts 4) (gOf (arrAssign arrW7))

theorem cmul_G4_G4 : ∀ c, cmul G4 G4 c = H4 c := by native_decide

theorem cubic_G4 : ∀ c, cmul G4 H4 c = (((39 : ℤ) • H4 + (1221 : ℤ) • G4 + (3285 : ℤ) • (delta0 : V 4 → GZ) : V 4 → GZ)) c := by
  native_decide

/-- **(M + 3)(M² − 42M − 1095) = 0** for the sign matrix of the optimal W(7,2) witness. -/
theorem Mg_W7wit_cubic :
    Mg (Wpts 4) (gOf (arrAssign arrW7)) * (Mg (Wpts 4) (gOf (arrAssign arrW7)) * Mg (Wpts 4) (gOf (arrAssign arrW7)))
      = (39 : ℂ) • (Mg (Wpts 4) (gOf (arrAssign arrW7)) * Mg (Wpts 4) (gOf (arrAssign arrW7)))
        + (1221 : ℂ) • Mg (Wpts 4) (gOf (arrAssign arrW7)) + (3285 : ℂ) • (1 : Matrix (Bas 4) (Bas 4) ℂ) := by
  have hG : toMat G4 = Mg (Wpts 4) (gOf (arrAssign arrW7)) := toMat_coefOf _ _
  have hH : toMat H4 = Mg (Wpts 4) (gOf (arrAssign arrW7)) * Mg (Wpts 4) (gOf (arrAssign arrW7)) := by
    rw [← hG, ← toMat_cmul, funext cmul_G4_G4]
  rw [← hH, ← hG, ← toMat_cmul, funext cubic_G4, toMat_add, toMat_add, toMat_smul, toMat_smul, toMat_smul,
    toMat_delta0]
  push_cast; rfl

/-- **4-qubit maximal magic is attained**: some state has Σ_{a≠0} |⟨P_a⟩| = (21 + 16√6)‖v‖². -/
theorem stabnorm_W4_attained : ∃ v : Bas 4 → ℂ, v ≠ 0 ∧
    ∑ a ∈ Wpts 4, |ev v a| = (21 + 16 * Real.sqrt 6) * ∑ i, Complex.normSq (v i) := by
  set r := Real.sqrt 6
  have hr : r ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : 2 < r := by nlinarith
  have hP := Mg_W7wit_cubic
  have e1 : ((21 + 16 * r + (21 - 16 * r) - 3 : ℝ) : ℂ) = 39 := by push_cast; ring
  have e2 : ((3 * (21 + 16 * r) + 3 * (21 - 16 * r) - (21 + 16 * r) * (21 - 16 * r) : ℝ) : ℂ) = 1221 := by
    have : (3 * (21 + 16 * r) + 3 * (21 - 16 * r) - (21 + 16 * r) * (21 - 16 * r) : ℝ) = 1221 := by nlinarith
    rw [this]; norm_num
  have e3 : ((-3 * (21 + 16 * r) * (21 - 16 * r) : ℝ) : ℂ) = 3285 := by
    have : (-3 * (21 + 16 * r) * (21 - 16 * r) : ℝ) = 3285 := by nlinarith
    rw [this]; norm_num
  obtain ⟨v, hv0, hge⟩ := attain_of_cubic (Wpts 4) (zero_not_mem_W 4) (gOf (arrAssign arrW7)) (gOf_pm _)
    (21 + 16 * r) (21 - 16 * r) (by linarith) (by rw [card_Wpts]; norm_num) (by rw [e1, e2, e3]; exact hP)
  exact ⟨v, hv0, le_antisymm (stabnorm_W4_le v) hge⟩

end PauliCtx.Spectral
