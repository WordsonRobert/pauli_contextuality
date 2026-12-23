import PauliContextuality.SectionDirect
import PauliContextuality.SectionQSecGen
import FourQubitMagic.FourQubitCDExact

/-
# deg W(7,2) = 1575 and deg Q⁺(9,2) = 6975 in one build

Zhaoting Ye's library (`FourQubitMagic`, MIT; github.com/LingyeNBird/four-qubit-contextuality-magic,
backported here from Lean/Mathlib v4.36.0 to v4.31.0 with proof-preserving edits only) proves, kernel-only,
`frustPairs_W72_ge_1575`: every ±1 sign assignment of the 255 non-identity 4-qubit Paulis has at least
6·1575 frustrated ordered commuting pairs (via deg Q⁻(7,2) ≥ 315 on all 120 elliptic quadrics and double counting).

Ye's labels `PauliIdx 4` are definitionally our `V 4`. Ye's line signs `gammaBit` and ours (`sgnF`) differ by the
coboundary of `q⁺` (on commuting pairs, `gammaBit = sgnF + δhY` with `hY(p) = C(#Y(p),2) mod 2`); this and `symp = omega` are checked
`symp = omega` is proved for every n (`symp_eq_omega`); the twist `C(#Y,2) mod 2` (`gamma_cob4`) is checked by
`native_decide` on 4 qubits. The section bound comes from the kernel-only general theorem `QPs_sec_gen`.

Result: `W7_ge_1575` (deg W(7,2) ≥ 1575), `W7_eq_1575`, and with R22 (`QPs_sec_gen 2`) and the witness
`Qp9_le_6975`: **`QPs5_eq_6975` : deg Q⁺(9,2) = 6975**.
-/

namespace PauliCtx.SectionSquare

open Spectral Config

theorem symp_eq_omega {n : ℕ} (p q : V n) : FourQubitMagic.symp p q = omega p q := by
  rw [omega_eq_dot]; rfl

theorem symp_eq_omega4 : ∀ p q : V 4, FourQubitMagic.symp p q = omega p q := fun p q => symp_eq_omega p q

/-- `C(#Y, 2) mod 2`: the twist between Ye's Hermitian Paulis and ours -/
def hY (p : V 4) : F := ((ycount p).choose 2 : F)

theorem gamma_cob4 : ∀ p q : V 4, p ≠ 0 → q ≠ 0 → p ≠ q → omega p q = 0 →
    FourQubitMagic.FourQubitCD.gammaBit p q = sgnF (p, q) + hY p + hY q + hY (p + q) := by
  native_decide

/-- the ±1 assignment attached to a 0/1 assignment, twisted by `hY` -/
def yeSign (s : V 4 → F) (p : V 4) : ℤ := if p = 0 then 0 else pm (s p + hY p)

theorem yeSign_isSignAssign (s : V 4 → F) : FourQubitMagic.FourQubitCD.IsSignAssign (yeSign s) := by
  refine ⟨by simp [yeSign], fun p hp => ?_⟩
  unfold yeSign pm; simp only [hp, if_false]; split_ifs <;> simp

theorem pm_eq_neg_one (x : F) : pm x = -1 ↔ x ≠ 0 := by
  unfold pm; split_ifs with h <;> simp [h]

theorem gammaSgn_eq_pm (p q : V 4) : FourQubitMagic.FourQubitCD.gammaSgn p q =
    pm (FourQubitMagic.FourQubitCD.gammaBit p q) := rfl

theorem frustPairs_yeSign (s : V 4 → F) :
    FourQubitMagic.FourQubitCD.frustPairs (FourQubitMagic.FourQubitCD.nzPts 4) (yeSign s) =
      ((OP (Wpts 4)).filter (violP s)).card := by
  unfold FourQubitMagic.FourQubitCD.frustPairs
  apply congrArg Finset.card
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, FourQubitMagic.FourQubitCD.nzPts, OP, Wpts,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨hp, hq⟩, hne, hs, hf⟩
    have hw : omega p q = 0 := by rw [← symp_eq_omega4]; exact hs
    have hpq : p + q ≠ 0 := by
      intro h; apply hne
      have : p + q + q = q := by rw [h, zero_add]
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
    refine ⟨⟨⟨hp, hq⟩, hw, hpq⟩, ?_⟩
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
  · rintro ⟨⟨⟨hp, hq⟩, hw, hpq⟩, hv⟩
    have hne : p ≠ q := by
      rintro rfl; exact hpq (CharTwo.add_self_eq_zero p)
    refine ⟨⟨hp, hq⟩, hne, by rw [symp_eq_omega4]; exact hw, ?_⟩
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

/-- **deg W(7,2) ≥ 1575**, from Ye's kernel proof. -/
theorem W7_ge_1575 : 1575 ≤ (W 4).deg := by
  obtain ⟨s, hs⟩ := (W 4).exists_opt
  have h := FourQubitMagic.frustPairs_W72_ge_1575 (yeSign_isSignAssign s)
  rw [frustPairs_yeSign] at h
  have h6 := six_mul_viol (Wpts 4) (zero_not_mem_W 4) s
  have h6' : ((OP (Wpts 4)).filter (violP s)).card = 6 * (W 4).deg := by
    rw [h6]; exact congrArg (6 * ·) hs
  omega

/-- **deg W(7,2) = 1575.** -/
theorem W7_eq_1575 : (W 4).deg = 1575 := le_antisymm W7_le_1575 W7_ge_1575

/-- **deg Q⁺(9,2) = 6975** (R17 sections + Ye's W(7,2) bound + the repository witness). -/
theorem QPs5_eq_6975 : (configX (QPs 5) (zero_notin_QPs _)).deg = 6975 := by
  refine le_antisymm ?_ ?_
  swap
  · -- the section bound from the general theorem (kernel-only) at 5 qubits
    have h := QPs_sec_gen 2
    rw [degQP_congr (show 2 + 2 + 1 = 5 from rfl)] at h
    have e : (W (2 + 2)).deg = (W 4).deg := rfl
    rw [e] at h
    norm_num at h
    have hw := W7_ge_1575
    generalize (configX (QPs 5) (zero_notin_QPs _)).deg = d at h ⊢
    generalize (W 4).deg = w at h hw
    omega
  have h := Qp9_le_6975
  have e : Qplus9 = configX (QPs 5) (zero_notin_QPs _) := rfl
  rw [e] at h; exact h

end PauliCtx.SectionSquare
