/-
SectionQPlus.lean — explicit upper bounds for the hyperbolic quadric Q⁺(2n−1,2) on n = 6 … 11 qubits.

The product rule for quadrics (`Spectral.sig_join`) gives σ for q⁺ = q⁺ ⊕ q⁺ from the blocks; what is
missing for Q⁺ is its line count, which the repository has only for Q⁻. It comes from a second product
rule, for commuting-pair counts:
  Np q u v w = #{(a,b) : q a = u, q b = v, ω(a,b) = w},
  Np (q₁ ⊕ q₂) u v w = Σ_{u',v',w'} Np q₁ u' v' w' · Np q₂ (u+u') (v+v') (w+w')     (`Np_join`),
together with  |OP(X_q)| + 3·#{q = 0} = Np q 0 0 0 + 2  for any quadratic form (`card_OP_quad`).
Block data (h₃, h₄ with τ₃, τ₄) are finite checks (`native_decide`, 64 or 256 points); the rest is kernel.
-/
import PauliContextuality.SectionQProdMain

namespace PauliCtx.SectionSquare

open Spectral Config

variable {M N₁ N₂ : ℕ}

theorem omega_joinV (a₁ b₁ : V N₁) (a₂ b₂ : V N₂) :
    omega (joinV a₁ a₂) (joinV b₁ b₂) = omega a₁ b₁ + omega a₂ b₂ := by
  unfold omega joinV; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem sum_joinV (f : V (N₁ + N₂) → ℕ) : ∑ a, f a = ∑ a₁ : V N₁, ∑ a₂ : V N₂, f (joinV a₁ a₂) := by
  rw [← (joinE (N₁ := N₁) (N₂ := N₂)).sum_comp, Fintype.sum_prod_type]; rfl

/-- commuting-pair counts by values of q -/
def Np (q : V M → F) (u v w : F) : ℕ :=
  ∑ a, ∑ b, if q a = u ∧ q b = v ∧ omega a b = w then 1 else 0

theorem ind_conv (x y z x' y' z' u v w : F) :
    (if x + x' = u ∧ y + y' = v ∧ z + z' = w then 1 else 0 : ℕ) =
      ∑ u' : F, ∑ v' : F, ∑ w' : F, (if x = u' ∧ y = v' ∧ z = w' then 1 else 0) *
        (if x' = u + u' ∧ y' = v + v' ∧ z' = w + w' then 1 else 0) := by
  revert x y z x' y' z' u v w; decide

theorem Np_join (q₁ : V N₁ → F) (q₂ : V N₂ → F) (u v w : F) :
    Np (qjoin q₁ q₂) u v w =
      ∑ u' : F, ∑ v' : F, ∑ w' : F, Np q₁ u' v' w' * Np q₂ (u + u') (v + v') (w + w') := by
  unfold Np
  rw [sum_joinV]
  have e1 : ∀ (a₁ : V N₁) (a₂ : V N₂), (∑ b : V (N₁ + N₂),
      if qjoin q₁ q₂ (joinV a₁ a₂) = u ∧ qjoin q₁ q₂ b = v ∧ omega (joinV a₁ a₂) b = w then 1 else 0) =
      ∑ b₁ : V N₁, ∑ b₂ : V N₂, ∑ u' : F, ∑ v' : F, ∑ w' : F,
        (if q₁ a₁ = u' ∧ q₁ b₁ = v' ∧ omega a₁ b₁ = w' then 1 else 0) *
        (if q₂ a₂ = u + u' ∧ q₂ b₂ = v + v' ∧ omega a₂ b₂ = w + w' then 1 else 0) := by
    intro a₁ a₂
    rw [sum_joinV]
    simp only [qjoin_joinV, omega_joinV, ind_conv]
  simp only [e1]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset (V N₁))),
    Finset.sum_comm (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset (V N₂)))]

theorem sumF2 (f : F → ℕ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem V_add_self (a : V M) : a + a = 0 := by
  ext i
  · exact F_add_self (a.1 i)
  · exact F_add_self (a.2 i)

theorem omega_zero_left (b : V M) : omega 0 b = 0 := by simp [omega]
theorem omega_zero_right (a : V M) : omega a 0 = 0 := by simp [omega]

/-- for a quadratic form, ordered lines of its singular set = commuting singular pairs − 3·#zeros + 2 -/
theorem card_OP_quad (q : V M → F) (hq : IsQForm q) (h0 : q 0 = 0) :
    (OP (Xq q)).card + 3 * lvl q 0 = Np q 0 0 0 + 2 := by
  have hO : (OP (Xq q)).card = ∑ a, ∑ b,
      if (a ≠ 0 ∧ q a = 0) ∧ (b ≠ 0 ∧ q b = 0) ∧ omega a b = 0 ∧ a ≠ b then 1 else 0 := by
    rw [OP, Finset.card_filter, Finset.sum_product]
    simp only [Xq, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ≠ 0 ∧ q a = 0
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ≠ 0 ∧ q b = 0
      · rw [if_pos hb]
        by_cases hw : omega a b = 0
        · have e : q (a + b) = 0 := by rw [hq, ha.2, hb.2, hw]; decide
          by_cases hab : a = b
          · subst hab; simp [hw, V_add_self]
          · have : a + b ≠ 0 := fun h => hab (by
              have := congrArg (· + b) h
              rwa [add_assoc, V_add_self, add_zero, zero_add] at this)
            simp [ha, hb, hw, e, this, hab]
        · simp [hw]
      · rw [if_neg hb]; simp [hb]
    · rw [if_neg ha]; simp [ha]
  have hX : (Xq q).card = ∑ a, if a ≠ 0 ∧ q a = 0 then 1 else 0 := by rw [Xq, Finset.card_filter]
  have hl : lvl q 0 = ∑ a, if q a = 0 then 1 else 0 := by rw [lvl, Finset.card_filter]
  have hc := card_Xq q h0
  have key : ∀ a b, (if q a = 0 ∧ q b = 0 ∧ omega a b = 0 then 1 else 0 : ℕ) =
      (if (a ≠ 0 ∧ q a = 0) ∧ (b ≠ 0 ∧ q b = 0) ∧ omega a b = 0 ∧ a ≠ b then 1 else 0) +
      (if a = 0 then (if q b = 0 then 1 else 0) else 0) +
      (if b = 0 then (if a ≠ 0 ∧ q a = 0 then 1 else 0) else 0) +
      (if a = b then (if a ≠ 0 ∧ q a = 0 then 1 else 0) else 0) := by
    intro a b
    by_cases ha0 : a = 0
    · subst ha0; by_cases hb0 : b = 0
      · subst hb0; simp [h0, omega_zero_left]
      · simp [h0, omega_zero_left, Ne.symm hb0, hb0]
    · by_cases hb0 : b = 0
      · subst hb0; simp [h0, omega_zero_right, ha0]
      · by_cases hab : a = b
        · subst hab; simp [ha0, omega_self]
        · simp [ha0, hb0, hab]
  have hN : Np q 0 0 0 = (OP (Xq q)).card + lvl q 0 + 2 * (Xq q).card := by
    unfold Np
    simp only [key, Finset.sum_add_distrib]
    rw [hO, hl, hX]
    simp [Finset.sum_ite_eq', Finset.sum_ite_eq]
    ring
  omega

/-! ### the hyperbolic quadric -/

/-- the nonzero singular points of q⁺ on N qubits: the hyperbolic quadric Q⁺(2N−1,2) -/
def QPs (N : ℕ) : Finset (V N) := Finset.univ.filter (fun p => p ≠ 0 ∧ qplus p = 0)

theorem zero_notin_QPs (N : ℕ) : (0 : V N) ∉ QPs N := by simp [QPs]

theorem Xq_qplus (N : ℕ) : Xq (qplus (n := N)) = QPs N := rfl

theorem qjoin_qplus : qjoin (qplus (n := N₁)) (qplus (n := N₂)) = qplus := by
  funext a
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (joinE (N₁ := N₁) (N₂ := N₂)).surjective a
  rw [joinE_apply, qjoin_joinV, qplus_joinV]

/-- turning σ, the zero count and the pair count into an upper bound, for any quadratic form -/
theorem deg_Xq_le_of (q s : V M → F) (hq : IsQForm q) (hq0 : q 0 = 0) (X : Finset (V M))
    (h0X : (0 : V M) ∉ X) (hX : Xq q = X) (σ : ℤ) (hσ : sigQ q s = σ) (n0 P Vt : ℕ)
    (hn0 : lvl q 0 = n0) (hP : Np q 0 0 0 = P)
    (hV : 12 * (Vt : ℤ) = 1 + 3 * ((n0 : ℤ) - 1) + ((P : ℤ) + 2 - 3 * n0) - σ) :
    (configX X h0X).deg ≤ Vt := by
  have hc := card_Xq q hq0
  have hO := card_OP_quad q hq hq0
  have h6 := six_mul_card (Xq q) (zero_not_mem_Xq q)
  rw [sigQ_eq q X h0X hX s] at hσ
  subst hX
  have hd := deg_le (configX (Xq q) (zero_not_mem_Xq q)) s
  have : ((configX (Xq q) (zero_not_mem_Xq q)).violated s).card = Vt := by omega
  exact this ▸ hd

/-- a table of eight values indexed by (u, v, w) ∈ F³ -/
def tab8 (a b c d e f g h : ℕ) (u v w : F) : ℕ :=
  if u = 0 then (if v = 0 then (if w = 0 then a else b) else (if w = 0 then c else d))
  else (if v = 0 then (if w = 0 then e else f) else (if w = 0 then g else h))

theorem np_h3 : ∀ u v w : F, Np (qplus (n := 3)) u v w = tab8 736 560 448 560 448 560 448 336 u v w := by
  native_decide
theorem np_h4 : ∀ u v w : F, Np (qplus (n := 4)) u v w =
    tab8 9856 8640 7680 8640 7680 8640 7680 6720 u v w := by
  native_decide

theorem np_33 : ∀ u v w : F, Np (qplus (n := 3 + 3)) u v w =
    tab8 2197504 2128896 2064384 2128896 2064384 2128896 2064384 1999872 u v w := by
  intro u v w
  rw [← qjoin_qplus, Np_join]
  simp only [sumF2, np_h3]
  revert u v w; decide

theorem np_44 : ∀ u v w : F, Np (qplus (n := 4 + 4)) u v w =
    tab8 543195136 538951680 534773760 538951680 534773760 538951680 534773760 530595840 u v w := by
  intro u v w
  rw [← qjoin_qplus, Np_join]
  simp only [sumF2, np_h4]
  revert u v w; decide

theorem lvl_qplus_join (t : F) :
    lvl (qplus (n := N₁ + N₂)) t = lvl (qplus (n := N₁)) 0 * lvl (qplus (n := N₂)) t +
      lvl (qplus (n := N₁)) 1 * lvl (qplus (n := N₂)) (1 + t) := by
  rw [← qjoin_qplus, card_qjoin]

theorem sig_join_qplus (s₁ : V N₁ → F) (s₂ : V N₂ → F) (hs₁ : s₁ 0 = 0) (hs₂ : s₂ 0 = 0) :
    3 * sigQ (qplus (n := N₁ + N₂)) (sjoin s₁ s₂) =
      3 * sigQ qplus s₁ * sigQ qplus s₂ + (tauW s₁ - sigQ qplus s₁) * (tauW s₂ - sigQ qplus s₂) := by
  rw [← qjoin_qplus]
  exact sig_join _ _ isQForm_qplus isQForm_qplus qplus_zero' qplus_zero' _ _ hs₁ hs₂

/-- h₃ ⊕ h₃ : σ, τ and level sets -/
theorem pp33 : sigQ (qplus (n := 3 + 3)) (sjoin qt3 qt3) = 469456 ∧ tauW (sjoin qt3 qt3) = 1752976 ∧
    lvl (qplus (n := 3 + 3)) 0 = 2080 ∧ lvl (qplus (n := 3 + 3)) 1 = 2016 := by
  have h := sig_join_qplus qt3 qt3 qt3_zero qt3_zero
  rw [sig_h3, tau_qt3] at h
  have ht := tau_mul qt3 qt3 qt3_zero qt3_zero
  have h0 := lvl_qplus_join (N₁ := 3) (N₂ := 3) 0
  have h1 := lvl_qplus_join (N₁ := 3) (N₂ := 3) 1
  rw [F10, h3_n0, h3_n1] at h0
  rw [F11, h3_n0, h3_n1] at h1
  exact ⟨by linarith, by rw [ht, tau_qt3]; norm_num, by omega, by omega⟩

/-- h₄ ⊕ h₄ -/
theorem pp44 : sigQ (qplus (n := 4 + 4)) (sjoin qt4 qt4) = 50999056 ∧ tauW (sjoin qt4 qt4) = 195888016 ∧
    lvl (qplus (n := 4 + 4)) 0 = 32896 ∧ lvl (qplus (n := 4 + 4)) 1 = 32640 := by
  have h := sig_join_qplus qt4 qt4 qt4_zero qt4_zero
  rw [sig_h4, tau_qt4] at h
  have ht := tau_mul qt4 qt4 qt4_zero qt4_zero
  have h0 := lvl_qplus_join (N₁ := 4) (N₂ := 4) 0
  have h1 := lvl_qplus_join (N₁ := 4) (N₂ := 4) 1
  rw [F10, h4_n0, h4_n1] at h0
  rw [F11, h4_n0, h4_n1] at h1
  exact ⟨by linarith, by rw [ht, tau_qt4]; norm_num, by omega, by omega⟩

/-- **6 qubits (3 + 3).** deg Q⁺(11,2) ≤ 144004. -/
theorem QPs6_le : (configX (QPs 6) (zero_notin_QPs 6)).deg ≤ 144004 := by
  obtain ⟨hσ, -, hn, -⟩ := pp33
  have hp : Np (qplus (n := 3 + 3)) 0 0 0 = 2197504 := np_33 0 0 0
  exact deg_Xq_le_of (qplus (n := 3 + 3)) (sjoin qt3 qt3) isQForm_qplus qplus_zero' (QPs 6)
    (zero_notin_QPs 6) (Xq_qplus 6) _ hσ _ _ 144004 hn hp (by norm_num)

/-- **7 qubits (4 + 3).** deg Q⁺(13,2) ≤ 2455404. -/
theorem QPs7_le : (configX (QPs 7) (zero_notin_QPs 7)).deg ≤ 2455404 := by
  have h := sig_join_qplus qt4 qt3 qt4_zero qt3_zero
  rw [sig_h4, sig_h3, tau_qt4, tau_qt3] at h
  have hσ : sigQ (qplus (n := 4 + 3)) (sjoin qt4 qt3) = 4884208 := by linarith
  have hn := lvl_qplus_join (N₁ := 4) (N₂ := 3) 0
  rw [F10, h4_n0, h4_n1, h3_n0, h3_n1] at hn
  have hp := Np_join (qplus (n := 4)) (qplus (n := 3)) 0 0 0
  rw [qjoin_qplus] at hp
  simp only [sumF2, np_h4, np_h3] at hp
  have hp' : Np (qplus (n := 4 + 3)) 0 0 0 = 34349056 := by rw [hp]; decide
  exact deg_Xq_le_of (qplus (n := 4 + 3)) (sjoin qt4 qt3) isQForm_qplus qplus_zero' (QPs 7)
    (zero_notin_QPs 7) (Xq_qplus 7) _ hσ _ _ 2455404 hn hp' (by norm_num)

/-- **8 qubits (4 + 4).** deg Q⁺(15,2) ≤ 41016340. -/
theorem QPs8_le : (configX (QPs 8) (zero_notin_QPs 8)).deg ≤ 41016340 := by
  obtain ⟨hσ, -, hn, -⟩ := pp44
  have hp : Np (qplus (n := 4 + 4)) 0 0 0 = 543195136 := np_44 0 0 0
  exact deg_Xq_le_of (qplus (n := 4 + 4)) (sjoin qt4 qt4) isQForm_qplus qplus_zero' (QPs 8)
    (zero_notin_QPs 8) (Xq_qplus 8) _ hσ _ _ 41016340 hn hp (by norm_num)

/-- **9 qubits (3 + 3 + 3).** deg Q⁺(17,2) ≤ 671149584. -/
theorem QPs9_le : (configX (QPs 9) (zero_notin_QPs 9)).deg ≤ 671149584 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := pp33
  have h := sig_join_qplus (sjoin qt3 qt3) qt3 (sjoin_zero qt3_zero qt3_zero) qt3_zero
  rw [hs, ht, sig_h3, tau_qt3] at h
  have hσ : sigQ (qplus (n := 3 + 3 + 3)) (sjoin (sjoin qt3 qt3) qt3) = 586602304 := by linarith
  have hn := lvl_qplus_join (N₁ := 3 + 3) (N₂ := 3) 0
  rw [F10, hn0, hn1, h3_n0, h3_n1] at hn
  have hp := Np_join (qplus (n := 3 + 3)) (qplus (n := 3)) 0 0 0
  rw [qjoin_qplus] at hp
  simp only [sumF2, np_33, np_h3] at hp
  have hp' : Np (qplus (n := 3 + 3 + 3)) 0 0 0 = 8640397312 := by rw [hp]; decide
  exact deg_Xq_le_of (qplus (n := 3 + 3 + 3)) (sjoin (sjoin qt3 qt3) qt3) isQForm_qplus qplus_zero'
    (QPs 9) (zero_notin_QPs 9) (Xq_qplus 9) _ hσ _ _ 671149584 hn hp' (by norm_num)

/-- **10 qubits (3 + 3 + 4).** deg Q⁺(19,2) ≤ 10971429616. -/
theorem QPs10_le : (configX (QPs 10) (zero_notin_QPs 10)).deg ≤ 10971429616 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := pp33
  have h := sig_join_qplus (sjoin qt3 qt3) qt4 (sjoin_zero qt3_zero qt3_zero) qt4_zero
  rw [hs, ht, sig_h4, tau_qt4] at h
  have hσ : sigQ (qplus (n := 3 + 3 + 4)) (sjoin (sjoin qt3 qt3) qt4) = 6184975552 := by linarith
  have hn := lvl_qplus_join (N₁ := 3 + 3) (N₂ := 4) 0
  rw [F10, hn0, hn1, h4_n0, h4_n1] at hn
  have hp := Np_join (qplus (n := 3 + 3)) (qplus (n := 4)) 0 0 0
  rw [qjoin_qplus] at hp
  simp only [sumF2, np_33, np_h4] at hp
  have hp' : Np (qplus (n := 3 + 3 + 4)) 0 0 0 = 137842130944 := by rw [hp]; decide
  exact deg_Xq_le_of (qplus (n := 3 + 3 + 4)) (sjoin (sjoin qt3 qt3) qt4) isQForm_qplus qplus_zero'
    (QPs 10) (zero_notin_QPs 10) (Xq_qplus 10) _ hσ _ _ 10971429616 hn hp' (by norm_num)

/-- **11 qubits (4 + 4 + 3).** deg Q⁺(21,2) ≤ 178082843856. -/
theorem QPs11_le : (configX (QPs 11) (zero_notin_QPs 11)).deg ≤ 178082843856 := by
  obtain ⟨hs, ht, hn0, hn1⟩ := pp44
  have h := sig_join_qplus (sjoin qt4 qt4) qt3 (sjoin_zero qt4_zero qt4_zero) qt3_zero
  rw [hs, ht, sig_h3, tau_qt3] at h
  have hσ : sigQ (qplus (n := 4 + 4 + 3)) (sjoin (sjoin qt4 qt4) qt3) = 65252451904 := by linarith
  have hn := lvl_qplus_join (N₁ := 4 + 4) (N₂ := 3) 0
  rw [F10, hn0, hn1, h3_n0, h3_n1] at hn
  have hp := Np_join (qplus (n := 4 + 4)) (qplus (n := 3)) 0 0 0
  rw [qjoin_qplus] at hp
  simp only [sumF2, np_44, np_h3] at hp
  have hp' : Np (qplus (n := 4 + 4 + 3)) 0 0 0 = 2202246578176 := by rw [hp]; decide
  exact deg_Xq_le_of (qplus (n := 4 + 4 + 3)) (sjoin (sjoin qt4 qt4) qt3) isQForm_qplus qplus_zero'
    (QPs 11) (zero_notin_QPs 11) (Xq_qplus 11) _ hσ _ _ 178082843856 hn hp' (by norm_num)

end PauliCtx.SectionSquare
