/-
SectionQProdMain.lean — explicit upper bounds for the elliptic quadric Q⁻(2n−1,2) on n = 6 … 11 qubits,
from the product rule for quadrics (`Spectral.sig_join`).

Split the qubits as an elliptic block (3 or 4 qubits) followed by hyperbolic blocks (3 or 4 qubits).
The elliptic form is q⁻ = q⁺ + x₀ + z₀, and q⁻ on the whole space is the join of q⁻ on the first
block with q⁺ on the rest (`qjoin_qmi`). On each block we use the optimal W-assignments τ₃ (Hoggar,
W(5,2) = 63) and τ₄ (W(7,2) = 1575). The block data σ(e₃) = 244, σ(h₃) = 484, σ(e₄) = 3004, σ(h₄) = 4732
are finite checks (`native_decide`, 64 or 256 points); everything else is a kernel proof.
-/
import PauliContextuality.SectionQProd
import PauliContextuality.GeoBounds
import PauliContextuality.SectionBounds

namespace PauliCtx.SectionSquare

open Spectral Config


variable {M N₁ N₂ : ℕ}

/-- the form q⁺ + x_i + z_i (elliptic for any coordinate `i`) -/
def qmi (i : Fin M) : V M → F := fun a => qplus a + a.1 i + a.2 i

theorem isQForm_qplus : IsQForm (qplus (n := M)) := fun a b => qplus_add a b

theorem isQForm_qmi (i : Fin M) : IsQForm (qmi i) := by
  intro a b; simp only [qmi, qplus_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

theorem qplus_zero' : qplus (0 : V M) = 0 := by simp [qplus]

theorem qmi_zero (i : Fin M) : qmi i 0 = 0 := by simp [qmi, qplus]

theorem qplus_joinV (a₁ : V N₁) (a₂ : V N₂) : qplus (joinV a₁ a₂) = qplus a₁ + qplus a₂ := by
  unfold qplus joinV; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem qmi_joinV (i : Fin N₁) (a₁ : V N₁) (a₂ : V N₂) :
    qmi (Fin.castAdd N₂ i) (joinV a₁ a₂) = qmi i a₁ + qplus a₂ := by
  unfold qmi; rw [qplus_joinV]; simp only [joinV, Fin.append_left]; ring

/-- q⁻ on the whole space is the join of q⁻ on the first block with q⁺ on the second -/
theorem qjoin_qmi (i : Fin N₁) : qjoin (qmi i) (qplus (n := N₂)) = qmi (Fin.castAdd N₂ i) := by
  funext a
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (joinE (N₁ := N₁) (N₂ := N₂)).surjective a
  rw [joinE_apply, qjoin_joinV, qmi_joinV]

/-- the size of a level set of a form -/
def lvl (q : V M → F) (t : F) : ℕ := (Finset.univ.filter (fun a => q a = t)).card

/-- level sets of a joined form -/
theorem card_qjoin (q₁ : V N₁ → F) (q₂ : V N₂ → F) (t : F) :
    lvl (qjoin q₁ q₂) t =
      lvl q₁ 0 * lvl q₂ t +
      lvl q₁ 1 *
        lvl q₂ (1 + t) := by
  simp only [lvl, Finset.card_filter]
  rw [← (joinE (N₁ := N₁) (N₂ := N₂)).sum_comp, Fintype.sum_prod_type]
  simp only [joinE_apply, qjoin_joinV, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases F_two (q₁ x) with h | h <;> rcases F_two t with ht | ht <;>
    rcases F_two (q₂ y) with h2 | h2 <;> simp [h, ht, h2, show (1 : F) + 1 = 0 from by decide]

theorem card_qmi_cast (i : Fin N₁) (t : F) :
    lvl (qmi (Fin.castAdd N₂ i)) t =
      lvl (qmi i) 0 *
          lvl (qplus (n := N₂)) t +
      lvl (qmi i) 1 *
        lvl (qplus (n := N₂)) (1 + t) := by
  rw [← qjoin_qmi, card_qjoin]

theorem card_Xq (q : V M → F) (h0 : q 0 = 0) :
    (Xq q).card + 1 = lvl q 0 := by
  have : Xq q = (Finset.univ.filter (fun a => q a = 0)).erase 0 := by
    ext a; simp [Xq, and_comm]
  rw [this, Finset.card_erase_add_one]; · rfl
  simp [h0]

theorem sigQ_of (q s : V M → F) (h0 : q 0 = 0) (n0 P Vv : ℕ)
    (hn : lvl q 0 = n0) (hP : (OP (Xq q)).card = P)
    (hV : ((OP (Xq q)).filter (violP s)).card = Vv) :
    sigQ q s = 1 + 3 * ((n0 : ℤ) - 1) + P - 2 * Vv := by
  have h1 := card_Xq q h0
  have h2 := six_mul_card (Xq q) (zero_not_mem_Xq q)
  have h3 := six_mul_viol (Xq q) (zero_not_mem_Xq q) s
  unfold sigQ; omega

theorem sigQ_eq (q : V M → F) (X : Finset (V M)) (h0 : (0 : V M) ∉ X) (hX : Xq q = X) (s : V M → F) :
    sigQ q s = 1 + 3 * X.card + 6 * (configX X h0).lines.card - 12 * ((configX X h0).violated s).card := by
  subst hX; rfl

theorem qmi_zero_eq (N : ℕ) : qmi (0 : Fin (N + 1)) = qminus := by
  funext a; simp [qmi, qminus]

theorem Xq_qmi_zero (N : ℕ) : Xq (qmi (0 : Fin (N + 1))) = QMs N := by
  rw [qmi_zero_eq]; rfl

theorem sig_join_qmi (i : Fin N₁) (s₁ : V N₁ → F) (s₂ : V N₂ → F) (hs₁ : s₁ 0 = 0) (hs₂ : s₂ 0 = 0) :
    3 * sigQ (qmi (Fin.castAdd N₂ i)) (sjoin s₁ s₂) =
      3 * sigQ (qmi i) s₁ * sigQ qplus s₂ + (tauW s₁ - sigQ (qmi i) s₁) * (tauW s₂ - sigQ qplus s₂) := by
  rw [← qjoin_qmi]
  exact sig_join _ _ (isQForm_qmi i) isQForm_qplus (qmi_zero i) qplus_zero' _ _ hs₁ hs₂

/-- turning a value of σ into an upper bound for the elliptic quadric -/
theorem deg_QMs_le_of {N : ℕ} (hN : 1 ≤ N) (q s : V (N + 1) → F) (hq0 : q 0 = 0) (hX : Xq q = QMs N)
    (σ : ℤ) (hσ : sigQ q s = σ) (n0 L b Vt : ℕ)
    (hn0 : lvl q 0 = n0)
    (hb : 2 * b = 4 ^ N - 2 ^ N) (hL : 12 * L = (4 ^ N - 1) * (4 ^ N - 4) + 12 * (b * (b - 1)))
    (hV : 12 * (Vt : ℤ) = 1 + 3 * ((n0 : ℤ) - 1) + 6 * L - σ) :
    (configX (QMs N) zero_notin_QMs).deg ≤ Vt := by
  have hc := card_Xq q hq0
  rw [hX] at hc
  rw [sigQ_eq q (QMs N) zero_notin_QMs hX s] at hσ
  obtain ⟨hl, -⟩ := lines_QMs_eq hN L b hb hL
  have hd := deg_le (configX (QMs N) zero_notin_QMs) s
  rw [hl] at hσ
  rw [← hn0] at hV
  have : ((configX (QMs N) zero_notin_QMs).violated s).card = Vt := by omega
  omega

/-! ### the four blocks (finite checks) -/

/-- τ₃: the optimal W(5,2) assignment (63 violations) -/
def qt3 : V 3 → F := witnessAssign 3 (fun _ => true) witnessW5
/-- τ₄: the optimal W(7,2) assignment (1575 violations) -/
def qt4 : V 4 → F := arrAssign (N := 4) arrW7

theorem e3_n0 : lvl (qmi (0 : Fin 3)) 0 = 28 := by native_decide
theorem e3_n1 : lvl (qmi (0 : Fin 3)) 1 = 36 := by native_decide
theorem h3_n0 : lvl (qplus (n := 3)) 0 = 36 := by native_decide
theorem h3_n1 : lvl (qplus (n := 3)) 1 = 28 := by native_decide
theorem e4_n0 : lvl (qmi (0 : Fin 4)) 0 = 120 := by native_decide
theorem e4_n1 : lvl (qmi (0 : Fin 4)) 1 = 136 := by native_decide
theorem h4_n0 : lvl (qplus (n := 4)) 0 = 136 := by native_decide
theorem h4_n1 : lvl (qplus (n := 4)) 1 = 120 := by native_decide

theorem sig_e3 : sigQ (qmi (0 : Fin 3)) qt3 = 244 := by
  rw [sigQ_of _ _ (qmi_zero _) 28 270 54 e3_n0 (by native_decide) (by native_decide)]; norm_num
theorem sig_h3 : sigQ (qplus (n := 3)) qt3 = 484 := by
  rw [sigQ_of _ _ qplus_zero' 36 630 126 h3_n0 (by native_decide) (by native_decide)]; norm_num
theorem sig_e4 : sigQ (qmi (0 : Fin 4)) qt4 = 3004 := by
  rw [sigQ_of _ _ (qmi_zero _) 120 6426 1890 e4_n0 (by native_decide) (by native_decide)]; norm_num
theorem sig_h4 : sigQ (qplus (n := 4)) qt4 = 4732 := by
  rw [sigQ_of _ _ qplus_zero' 136 9450 2562 h4_n0 (by native_decide) (by native_decide)]; norm_num

theorem qt3_zero : qt3 0 = 0 := witW5_zero
theorem qt4_zero : qt4 0 = 0 := witW7_zero
theorem tau_qt3 : tauW qt3 = 1324 := tau3
theorem tau_qt4 : tauW qt4 = 13996 := tau4

/-! ### the bounds -/

/-- **6 qubits (3 + 3).** deg Q⁻(11,2) ≤ 131700, now from the product rule. -/
theorem QMs5_le_prod : (configX (QMs 5) zero_notin_QMs).deg ≤ 131700 := by
  have h := sig_join_qmi (N₂ := 3) (0 : Fin 3) qt3 qt3 qt3_zero qt3_zero
  rw [sig_e3, sig_h3, tau_qt3] at h
  have hσ : sigQ (qmi (Fin.castAdd 3 (0 : Fin 3))) (sjoin qt3 qt3) = 420496 := by linarith
  have hn := card_qmi_cast (N₂ := 3) (0 : Fin 3) 0
  rw [e3_n0, e3_n1, h3_n0, show (1 : F) + 0 = 1 from by decide, h3_n1] at hn
  have hX : Xq (qmi (Fin.castAdd 3 (0 : Fin 3))) = QMs 5 := Xq_qmi_zero 5
  exact deg_QMs_le_of (N := 5) (by norm_num) (qmi (Fin.castAdd 3 (0 : Fin 3)) : V (3 + 3) → F)
    (sjoin qt3 qt3 : V (3 + 3) → F) (qmi_zero _) hX _ hσ _ 332475 496 _ hn (by norm_num) (by norm_num)
    (by norm_num)

/-! ### two-block pieces, reused below -/

theorem F10 : (1 : F) + 0 = 1 := by decide
theorem F11 : (1 : F) + 1 = 0 := by decide

/-- e₃ ⊕ h₃ -/
theorem p33 : sigQ (qmi (Fin.castAdd 3 (0 : Fin 3))) (sjoin qt3 qt3) = 420496 ∧
    tauW (sjoin qt3 qt3) = 1752976 ∧
    lvl (qmi (Fin.castAdd 3 (0 : Fin 3))) 0 = 2016 ∧
    lvl (qmi (Fin.castAdd 3 (0 : Fin 3))) 1 = 2080 := by
  have h := sig_join_qmi (N₂ := 3) (0 : Fin 3) qt3 qt3 qt3_zero qt3_zero
  rw [sig_e3, sig_h3, tau_qt3] at h
  have ht := tau_mul qt3 qt3 qt3_zero qt3_zero
  rw [tau_qt3] at ht
  have h0 := card_qmi_cast (N₂ := 3) (0 : Fin 3) 0
  have h1 := card_qmi_cast (N₂ := 3) (0 : Fin 3) 1
  rw [F10, e3_n0, e3_n1, h3_n0, h3_n1] at h0
  rw [F11, e3_n0, e3_n1, h3_n0, h3_n1] at h1
  exact ⟨by linarith, by rw [ht]; norm_num, by omega, by omega⟩

/-- e₄ ⊕ h₃ -/
theorem p43 : sigQ (qmi (Fin.castAdd 3 (0 : Fin 4))) (sjoin qt4 qt3) = 4531696 ∧
    tauW (sjoin qt4 qt3) = 18530704 ∧
    lvl (qmi (Fin.castAdd 3 (0 : Fin 4))) 0 = 8128 ∧
    lvl (qmi (Fin.castAdd 3 (0 : Fin 4))) 1 = 8256 := by
  have h := sig_join_qmi (N₂ := 3) (0 : Fin 4) qt4 qt3 qt4_zero qt3_zero
  rw [sig_e4, sig_h3, tau_qt4, tau_qt3] at h
  have ht := tau_mul qt4 qt3 qt4_zero qt3_zero
  rw [tau_qt4, tau_qt3] at ht
  have h0 := card_qmi_cast (N₂ := 3) (0 : Fin 4) 0
  have h1 := card_qmi_cast (N₂ := 3) (0 : Fin 4) 1
  rw [F10, e4_n0, e4_n1, h3_n0, h3_n1] at h0
  rw [F11, e4_n0, e4_n1, h3_n0, h3_n1] at h1
  exact ⟨by linarith, by rw [ht]; norm_num, by omega, by omega⟩

/-- e₄ ⊕ h₄ -/
theorem p44 : sigQ (qmi (Fin.castAdd 4 (0 : Fin 4))) (sjoin qt4 qt4) = 48158224 ∧
    tauW (sjoin qt4 qt4) = 195888016 ∧
    lvl (qmi (Fin.castAdd 4 (0 : Fin 4))) 0 = 32640 ∧
    lvl (qmi (Fin.castAdd 4 (0 : Fin 4))) 1 = 32896 := by
  have h := sig_join_qmi (N₂ := 4) (0 : Fin 4) qt4 qt4 qt4_zero qt4_zero
  rw [sig_e4, sig_h4, tau_qt4] at h
  have ht := tau_mul qt4 qt4 qt4_zero qt4_zero
  rw [tau_qt4] at ht
  have h0 := card_qmi_cast (N₂ := 4) (0 : Fin 4) 0
  have h1 := card_qmi_cast (N₂ := 4) (0 : Fin 4) 1
  rw [F10, e4_n0, e4_n1, h4_n0, h4_n1] at h0
  rw [F11, e4_n0, e4_n1, h4_n0, h4_n1] at h1
  exact ⟨by linarith, by rw [ht]; norm_num, by omega, by omega⟩

/-- **7 qubits (4 + 3).** deg Q⁻(13,2) ≤ 2353708. -/
theorem QMs6_le : (configX (QMs 6) zero_notin_QMs).deg ≤ 2353708 := by
  obtain ⟨hσ, -, hn, -⟩ := p43
  exact deg_QMs_le_of (N := 6) (by norm_num) (qmi (Fin.castAdd 3 (0 : Fin 4)) : V (4 + 3) → F)
    (sjoin qt4 qt3 : V (4 + 3) → F) (qmi_zero _) (Xq_qmi_zero 6) _ hσ _ 5458635 2016 _ hn
    (by norm_num) (by norm_num) (by norm_num)

/-- **8 qubits (4 + 4).** deg Q⁻(15,2) ≤ 40204500. -/
theorem QMs7_le : (configX (QMs 7) zero_notin_QMs).deg ≤ 40204500 := by
  obtain ⟨hσ, -, hn, -⟩ := p44
  exact deg_QMs_le_of (N := 7) (by norm_num) (qmi (Fin.castAdd 4 (0 : Fin 4)) : V (4 + 4) → F)
    (sjoin qt4 qt4 : V (4 + 4) → F) (qmi_zero _) (Xq_qmi_zero 7) _ hσ _ 88419051 8128 _ hn
    (by norm_num) (by norm_num) (by norm_num)

/-- **9 qubits (3 + 3 + 3).** deg Q⁻(17,2) ≤ 663593296. -/
theorem QMs8_le : (configX (QMs 8) zero_notin_QMs).deg ≤ 663593296 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := p33
  have h := sig_join_qmi (N₂ := 3) (Fin.castAdd 3 (0 : Fin 3)) (sjoin qt3 qt3) qt3
    (sjoin_zero qt3_zero qt3_zero) qt3_zero
  rw [hs, ht, sig_h3, tau_qt3] at h
  have hσ : sigQ (qmi (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 3)))) (sjoin (sjoin qt3 qt3) qt3)
      = 576614464 := by linarith
  have hn := card_qmi_cast (N₂ := 3) (Fin.castAdd 3 (0 : Fin 3)) 0
  rw [F10, hn0, hn1, h3_n0, h3_n1] at hn
  exact deg_QMs_le_of (N := 8) (by norm_num)
    (qmi (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 3))) : V (3 + 3 + 3) → F)
    (sjoin (sjoin qt3 qt3) qt3 : V (3 + 3 + 3) → F) (qmi_zero _) (Xq_qmi_zero 8) _ hσ _
    1423223595 32640 _ hn (by norm_num) (by norm_num) (by norm_num)


/-- **10 qubits (4 + 3 + 3).** deg Q⁻(19,2) ≤ 10910313456. -/
theorem QMs9_le : (configX (QMs 9) zero_notin_QMs).deg ≤ 10910313456 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := p43
  have h := sig_join_qmi (N₂ := 3) (Fin.castAdd 3 (0 : Fin 4)) (sjoin qt4 qt3) qt3
    (sjoin_zero qt4_zero qt3_zero) qt3_zero
  rw [hs, ht, sig_h3, tau_qt3] at h
  have hσ : sigQ (qmi (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 4)))) (sjoin (sjoin qt4 qt3) qt3)
      = 6113063104 := by linarith
  have hn := card_qmi_cast (N₂ := 3) (Fin.castAdd 3 (0 : Fin 4)) 0
  rw [F10, hn0, hn1, h3_n0, h3_n1] at hn
  exact deg_QMs_le_of (N := 9) (by norm_num)
    (qmi (Fin.castAdd 3 (Fin.castAdd 3 (0 : Fin 4))) : V (4 + 3 + 3) → F)
    (sjoin (sjoin qt4 qt3) qt3 : V (4 + 3 + 3) → F) (qmi_zero _) (Xq_qmi_zero 9) _ hσ _
    22839208875 130816 _ hn (by norm_num) (by norm_num) (by norm_num)

/-- **11 qubits (4 + 4 + 3).** deg Q⁻(21,2) ≤ 177594267088. -/
theorem QMs10_le : (configX (QMs 10) zero_notin_QMs).deg ≤ 177594267088 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := p44
  have h := sig_join_qmi (N₂ := 3) (Fin.castAdd 4 (0 : Fin 4)) (sjoin qt4 qt4) qt3
    (sjoin_zero qt4_zero qt4_zero) qt3_zero
  rw [hs, ht, sig_h3, tau_qt3] at h
  have hσ : sigQ (qmi (Fin.castAdd 3 (Fin.castAdd 4 (0 : Fin 4)))) (sjoin (sjoin qt4 qt4) qt3)
      = 64672922176 := by linarith
  have hn := card_qmi_cast (N₂ := 3) (Fin.castAdd 4 (0 : Fin 4)) 0
  rw [F10, hn0, hn1, h3_n0, h3_n1] at hn
  exact deg_QMs_le_of (N := 10) (by norm_num)
    (qmi (Fin.castAdd 3 (Fin.castAdd 4 (0 : Fin 4))) : V (4 + 4 + 3) → F)
    (sjoin (sjoin qt4 qt4) qt3 : V (4 + 4 + 3) → F) (qmi_zero _) (Xq_qmi_zero 10) _ hσ _
    365966306475 523776 _ hn (by norm_num) (by norm_num) (by norm_num)

end PauliCtx.SectionSquare
