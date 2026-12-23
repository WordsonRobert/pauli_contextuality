import PauliContextuality.YeBridge
import PauliContextuality.QminusBridge

/-
# deg Q⁻(7,2) = 315 from Ye's orbit-DPLL proof

Our elliptic quadric on 4 qubits, `QM = {p ≠ 0 : q⁺(p) + x₀(p) + z₀(p) = 0}`, is Ye's `Qminus c₀` for the elliptic
centre `c₀ = Y ⊗ I ⊗ I ⊗ I` (`qminus_eq_quadForm`). With the same twisted sign map as for W(7,2), Ye's frustrated
pairs on `Qminus c₀` are 6 × our violated lines (`frustPairs_yeSign_QM`), so Ye's
`frustPairs_Qminus72_ge_315` gives deg Q⁻(7,2) ≥ 315; the repository witness gives ≤ 315.
-/

namespace PauliCtx.SectionSquare

open Spectral Config PauliCtx.Qm7

/-- `Y` on the first qubit -/
def c0 : V 4 := (Pi.single 0 1, Pi.single 0 1)

theorem qminus_eq_quadForm (p : V 4) : qminus p = FourQubitMagic.quadForm c0 p := by
  revert p; native_decide

theorem c0_mem_ell : c0 ∈ FourQubitMagic.FourQubitCD.ellCenters 4 := by
  decide

theorem frustPairs_yeSign_QM (s : V 4 → F) :
    FourQubitMagic.FourQubitCD.frustPairs (FourQubitMagic.FourQubitCD.Qminus c0) (yeSign s) =
      ((OP QM).filter (violP s)).card := by
  unfold FourQubitMagic.FourQubitCD.frustPairs
  apply congrArg Finset.card
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, FourQubitMagic.FourQubitCD.Qminus,
    FourQubitMagic.FourQubitCD.nzPts, OP, QM, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
    ← qminus_eq_quadForm]
  have hqm : ∀ a b : V 4, qminus (a + b) = qminus a + qminus b + omega a b := by
    intro a b; revert a b; native_decide
  constructor
  · rintro ⟨⟨⟨hp, hp0⟩, ⟨hq, hq0⟩⟩, hne, hs, hf⟩
    have hw : omega p q = 0 := by rw [← symp_eq_omega4]; exact hs
    have hpq : p + q ≠ 0 := by
      intro h; apply hne
      have : p + q + q = q := by rw [h, zero_add]
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
    refine ⟨⟨⟨⟨hp, hp0⟩, ⟨hq, hq0⟩⟩, hw, hpq, by rw [hqm, hp0, hq0, hw]; decide⟩, ?_⟩
    unfold yeSign at hf
    simp only [hp, hq, hpq, if_false, gammaSgn_eq_pm, ← pm_add, pm_eq_neg_one] at hf
    rw [gamma_cob4 p q hp hq hne hw] at hf
    unfold violP
    intro h; apply hf
    have e : sgnF (p, q) + hY p + hY q + hY (p + q) + (s p + hY p) + (s q + hY q) +
        (s (p + q) + hY (p + q)) = s (p, q).1 + s (p, q).2 + s ((p, q).1 + (p, q).2) + sgnF (p, q) := by
      simp only
      ring_nf
      simp only [CharTwo.two_eq_zero, mul_zero, add_zero]
    rw [e, h]
  · rintro ⟨⟨⟨⟨hp, hp0⟩, ⟨hq, hq0⟩⟩, hw, hpq, -⟩, hv⟩
    have hne : p ≠ q := by
      rintro rfl; exact hpq (CharTwo.add_self_eq_zero p)
    refine ⟨⟨⟨hp, hp0⟩, ⟨hq, hq0⟩⟩, hne, by rw [symp_eq_omega4]; exact hw, ?_⟩
    unfold yeSign
    simp only [hp, hq, hpq, if_false, gammaSgn_eq_pm, ← pm_add, pm_eq_neg_one]
    rw [gamma_cob4 p q hp hq hne hw]
    unfold violP at hv
    intro h; apply hv
    have e : sgnF (p, q) + hY p + hY q + hY (p + q) + (s p + hY p) + (s q + hY q) +
        (s (p + q) + hY (p + q)) = s (p, q).1 + s (p, q).2 + s ((p, q).1 + (p, q).2) + sgnF (p, q) := by
      simp only
      ring_nf
      simp only [CharTwo.two_eq_zero, mul_zero, add_zero]
    rw [← e, h]

/-- **deg Q⁻(7,2) ≥ 315**, from Ye's kernel proof. -/
theorem Qminus7_ge_315 : 315 ≤ Qminus7.deg := by
  obtain ⟨s, hs⟩ := Qminus7.exists_opt
  have h := FourQubitMagic.frustPairs_Qminus72_ge_315 c0_mem_ell (yeSign_isSignAssign s)
  rw [frustPairs_yeSign_QM] at h
  have h6 := six_mul_viol QM zero_not_mem_QM s
  have h6' : ((OP QM).filter (violP s)).card = 6 * Qminus7.deg := by
    rw [h6]; exact congrArg (6 * ·) hs
  omega

/-- **deg Q⁻(7,2) = 315** (the paper's open value; Lean, with Ye's lower bound). -/
theorem Qminus7_eq_315 : Qminus7.deg = 315 := le_antisymm Qminus7_le_315 Qminus7_ge_315

/-- the same in the section-square file's notation -/
theorem QMs3_eq_315 : (configX (QMs 3) zero_notin_QMs).deg = 315 := Qminus7_eq_315

end PauliCtx.SectionSquare
