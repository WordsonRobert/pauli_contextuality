import PauliContextuality.SectionQPlus
import PauliContextuality.QuadType

/-!
# Closed-form upper bounds on the degree of Q⁺ and Q⁻ for every number of qubits

* two new 4-qubit Pauli-assignments `qhi`, `qlo` with τ = 13996 (the maximum, they violate
  1575 lines of W(7,2)); `qhi` violates 315 lines of Q⁺(7,2), so it is optimal for both at once;
* the bias rule `xi_join`: ξ = 4σ − τ satisfies 3·ξ(join) = ξ₁·ξ₂;
* closed-form pair counts `npC_join`: 8·Np = 16ⁿ + ε 8ⁿ s₁ + 4ⁿ s₂, with ε multiplicative;
* the family theorem `fam_deg` and its transport to the standard quadrics (`famQP`, `famQM`);
* nine closed-form corollaries `QPs_fam3/4/8`, `QMs_fam1..6` covering every n ≥ 3, and the
  concrete values `QMs*_le_fam`, `QPs*_le_fam` for 6 to 14 qubits.
-/

namespace PauliCtx.SectionSquare

open Spectral Config

variable {M N N₁ N₂ : ℕ}

def arrH4hi : Array Bool := #[false, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, false, true, false, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, true, true, false, true, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, false, true, true, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, false, false, false, true, true, true, false, true, true, true, true, false, false, false, true, false, true, true, true, false, false, true, true, false, true, false, false, true, false, false, true, true, true, false, false, true, true, true, false, false, false, false, false, true, true, true, false, false, false, true, true, true, true, false, false, true, false, false, true, true, true, false, true, false, true, true, true, true, false, false, true, true, true, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, false, false]
def arrH4lo : Array Bool := #[false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, true, true, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, true, true, true, true, true, true, false, false, true, true, false, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false, true, false, true, true, false, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, false, true, true, false, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, false, false, true, true, true, true, true, true, false, false, false, true, true, false, true, false, true, false, false, true, false, false, true, true, true, false, true, true, false, false, false, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, true, false, false, true, false, true, true, false, true, true, true, true]

/-- a 4-qubit assignment optimal for W(7,2) (1575) and for Q⁺(7,2) (315) at once -/
def qhi : V 4 → F := arrAssign (N := 4) arrH4hi
/-- a W(7,2)-optimal assignment with many Q⁺ violations (475) -/
def qlo : V 4 → F := arrAssign (N := 4) arrH4lo

theorem qhi_zero : qhi 0 = 0 := by native_decide
theorem qlo_zero : qlo 0 = 0 := by native_decide

theorem tau_qhi : tauW qhi = 13996 := by
  have h := six_mul_viol (Wpts 4) (zero_not_mem_W 4) qhi
  rw [show ((OP (Wpts 4)).filter (violP qhi)).card = 9450 by
    rw [Wpts_eq, OP_filter]; native_decide] at h
  have hv : ((W 4).violated qhi).card = 1575 := by unfold W; omega
  unfold tauW; rw [hv, card_lines_W4]; norm_num

theorem tau_qlo : tauW qlo = 13996 := by
  have h := six_mul_viol (Wpts 4) (zero_not_mem_W 4) qlo
  rw [show ((OP (Wpts 4)).filter (violP qlo)).card = 9450 by
    rw [Wpts_eq, OP_filter]; native_decide] at h
  have hv : ((W 4).violated qlo).card = 1575 := by unfold W; omega
  unfold tauW; rw [hv, card_lines_W4]; norm_num

theorem sig_hhi : sigQ (qplus (n := 4)) qhi = 6076 := by
  rw [sigQ_of _ _ qplus_zero' 136 9450 1890 h4_n0 (by native_decide) (by native_decide)]; norm_num

theorem sig_hlo : sigQ (qplus (n := 4)) qlo = 4156 := by
  rw [sigQ_of _ _ qplus_zero' 136 9450 2850 h4_n0 (by native_decide) (by native_decide)]; norm_num

/-! ### the bias ξ = 4σ − τ is multiplicative -/

/-- **bias rule.** With ξ = 4σ − τ:  3 ξ(q₁ ⊕ q₂, s₁ ⊗ s₂) = ξ(q₁, s₁) · ξ(q₂, s₂). -/
theorem xi_join (q₁ : V N₁ → F) (q₂ : V N₂ → F) (hq₁ : IsQForm q₁) (hq₂ : IsQForm q₂)
    (h₁ : q₁ 0 = 0) (h₂ : q₂ 0 = 0) (s₁ : V N₁ → F) (s₂ : V N₂ → F) (hs₁ : s₁ 0 = 0) (hs₂ : s₂ 0 = 0) :
    3 * (4 * sigQ (qjoin q₁ q₂) (sjoin s₁ s₂) - tauW (sjoin s₁ s₂)) =
      (4 * sigQ q₁ s₁ - tauW s₁) * (4 * sigQ q₂ s₂ - tauW s₂) := by
  have h := sig_join q₁ q₂ hq₁ hq₂ h₁ h₂ s₁ s₂ hs₁ hs₂
  rw [tau_mul s₁ s₂ hs₁ hs₂]
  linear_combination 4 * h

theorem isQForm_qjoin {q₁ : V N₁ → F} {q₂ : V N₂ → F} (hq₁ : IsQForm q₁) (hq₂ : IsQForm q₂) :
    IsQForm (qjoin q₁ q₂) := by
  intro a b
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (joinE (N₁ := N₁) (N₂ := N₂)).surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (joinE (N₁ := N₁) (N₂ := N₂)).surjective b
  rw [joinE_apply, joinE_apply]
  rw [show joinV a₁ a₂ + joinV b₁ b₂ = joinV (a₁ + b₁) (a₂ + b₂) by
    ext i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [joinV]]
  rw [qjoin_joinV, qjoin_joinV, qjoin_joinV, omega_joinV, hq₁, hq₂]
  ring

/-! ### pair counts in closed form -/

def s1 (u v w : F) : ℤ :=
  if u = 0 then (if v = 0 then (if w = 0 then 3 else 1) else (if w = 0 then -1 else 1))
  else (if v = 0 then (if w = 0 then -1 else 1) else (if w = 0 then -1 else -3))
def s2 (u v w : F) : ℤ :=
  if u = 0 then (if v = 0 then (if w = 0 then 4 else -2) else (if w = 0 then 0 else -2))
  else (if v = 0 then (if w = 0 then 0 else -2) else (if w = 0 then 0 else 2))

/-- 8·Np for a non-degenerate form on n qubits of sign ε (ε = 1: hyperbolic, ε = −1: elliptic) -/
def npC (ε : ℤ) (n : ℕ) (u v w : F) : ℤ := 16 ^ n + ε * 8 ^ n * s1 u v w + 4 ^ n * s2 u v w

theorem sumF2Z (f : F → ℤ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

def npV (A B C : ℤ) (u v w : F) : ℤ := A + B * s1 u v w + C * s2 u v w

set_option maxHeartbeats 2000000 in
theorem npV_conv (A₁ B₁ C₁ A₂ B₂ C₂ : ℤ) (u v w : F) :
    ∑ a : F, ∑ b : F, ∑ c : F, npV A₁ B₁ C₁ a b c * npV A₂ B₂ C₂ (u + a) (v + b) (w + c) =
      8 * npV (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) u v w := by
  have h10 : (1 : F) ≠ 0 := by decide
  simp only [sumF2Z, add_zero]
  rcases F_two u with rfl | rfl <;> rcases F_two v with rfl | rfl <;> rcases F_two w with rfl | rfl <;>
    simp only [npV, s1, s2, F11, zero_add, h10, if_true, if_false] <;> ring

theorem npC_eq (ε : ℤ) (n : ℕ) : npC ε n = npV (16 ^ n) (ε * 8 ^ n) (4 ^ n) := by
  funext u v w; simp [npC, npV]

theorem npC_conv (ε₁ ε₂ : ℤ) (n₁ n₂ : ℕ) (u v w : F) :
    ∑ a : F, ∑ b : F, ∑ c : F, npC ε₁ n₁ a b c * npC ε₂ n₂ (u + a) (v + b) (w + c) =
      8 * npC (ε₁ * ε₂) (n₁ + n₂) u v w := by
  rw [npC_eq, npC_eq, npC_eq, npV_conv]
  congr 2 <;> ring

theorem npC_join (q₁ : V N₁ → F) (q₂ : V N₂ → F) (ε₁ ε₂ : ℤ) (n₁ n₂ : ℕ)
    (h₁ : ∀ u v w, 8 * (Np q₁ u v w : ℤ) = npC ε₁ n₁ u v w)
    (h₂ : ∀ u v w, 8 * (Np q₂ u v w : ℤ) = npC ε₂ n₂ u v w) :
    ∀ u v w, 8 * (Np (qjoin q₁ q₂) u v w : ℤ) = npC (ε₁ * ε₂) (n₁ + n₂) u v w := by
  intro u v w
  have key : 8 * (8 * (Np (qjoin q₁ q₂) u v w : ℤ)) = 8 * npC (ε₁ * ε₂) (n₁ + n₂) u v w := by
    rw [← npC_conv, Np_join]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [← h₁, ← h₂]; ring
  omega

theorem np_e3C : ∀ u v w : F, 8 * (Np (qmi (0 : Fin 3)) u v w : ℤ) = npC (-1) 3 u v w := by
  native_decide
theorem np_e4C : ∀ u v w : F, 8 * (Np (qmi (0 : Fin 4)) u v w : ℤ) = npC (-1) 4 u v w := by
  native_decide
theorem np_h3C : ∀ u v w : F, 8 * (Np (qplus (n := 3)) u v w : ℤ) = npC 1 3 u v w := by
  native_decide
theorem np_h4C : ∀ u v w : F, 8 * (Np (qplus (n := 4)) u v w : ℤ) = npC 1 4 u v w := by
  native_decide

/-! ### the type of a form -/

/-- q = qplus + ω(c, ·) -/
def HasC (q : V M → F) (c : V M) : Prop := ∀ x, q x = qplus x + omega c x

theorem hasC_qplus : HasC (qplus (n := M)) 0 := by
  intro x; simp [omega]

def Yv (i : Fin M) : V M := (Pi.single i 1, Pi.single i 1)

theorem hasC_qmi (i : Fin M) : HasC (qmi i) (Yv i) := by
  intro x
  unfold qmi omega Yv
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

theorem qplus_Yv (i : Fin M) : qplus (Yv i) = 1 := by
  unfold qplus Yv
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem hasC_qjoin {q₁ : V N₁ → F} {q₂ : V N₂ → F} {c₁ : V N₁} {c₂ : V N₂}
    (h₁ : HasC q₁ c₁) (h₂ : HasC q₂ c₂) : HasC (qjoin q₁ q₂) (joinV c₁ c₂) := by
  intro x
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (joinE (N₁ := N₁) (N₂ := N₂)).surjective x
  simp only [joinE_apply]
  rw [qjoin_joinV, qplus_joinV, omega_joinV, h₁, h₂]
  ring

theorem Xq_eq_secQ (q : V M → F) : Xq q = secQ q ⊤ := by
  ext x; simp [Xq, mem_secQ]

/-- the degree of the quadric of q depends only on its type -/
theorem deg_Xq_type (q : V M → F) (c : V M) (hc : HasC q c) (c₀ : V M) (hc₀ : qplus c₀ = 1) :
    (configX (Xq q) (zero_not_mem_Xq q)).deg =
      if qplus c = 0 then (configX (secQ (qplus : V M → F) ⊤) (zero_not_mem_secQ _ ⊤)).deg
      else (configX (secQ (fun x => qplus x + omega c₀ x) ⊤) (zero_not_mem_secQ _ ⊤)).deg := by
  rw [configX_deg_congr (Xq_eq_secQ q) _ (zero_not_mem_secQ q ⊤)]
  exact deg_secQ_type hc hc₀

/-! ### the degree from pair count and σ -/

theorem deg_Xq_le_np (q s : V M → F) (hq : IsQForm q) (hq0 : q 0 = 0) :
    12 * ((configX (Xq q) (zero_not_mem_Xq q)).deg : ℤ) ≤ (Np q 0 0 0 : ℤ) - sigQ q s := by
  have hc := card_Xq q hq0
  have hO := card_OP_quad q hq hq0
  have h6 := six_mul_card (Xq q) (zero_not_mem_Xq q)
  have hσ := sigQ_eq q (Xq q) (zero_not_mem_Xq q) rfl s
  have hd := deg_le (configX (Xq q) (zero_not_mem_Xq q)) s
  have : (12 : ℤ) * ((configX (Xq q) (zero_not_mem_Xq q)).violated s).card = Np q 0 0 0 - sigQ q s := by
    rw [hσ]; push_cast; omega
  have hd' : ((configX (Xq q) (zero_not_mem_Xq q)).deg : ℤ) ≤
      ((configX (Xq q) (zero_not_mem_Xq q)).violated s).card := by exact_mod_cast hd
  linarith

/-! ### families: appending 3-qubit blocks -/

def dk (N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => dk N k + 3

theorem dk_eq (N k : ℕ) : dk N k = N + 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dk, ih]; ring

def qk (q : V N → F) (b : V 3 → F) : (k : ℕ) → V (dk N k) → F
  | 0 => q
  | k + 1 => qjoin (qk q b k) b

def sk (s : V N → F) : (k : ℕ) → V (dk N k) → F
  | 0 => s
  | k + 1 => sjoin (sk s k) qt3

def ck (c : V N) (cb : V 3) : (k : ℕ) → V (dk N k)
  | 0 => c
  | k + 1 => joinV (ck c cb k) cb

theorem fam_data (q : V N → F) (b : V 3 → F) (s : V N → F) (hq : IsQForm q) (hq0 : q 0 = 0)
    (hs0 : s 0 = 0) (hb : IsQForm b) (hb0 : b 0 = 0) (ε₀ εb : ℤ)
    (hnq : ∀ u v w, 8 * (Np q u v w : ℤ) = npC ε₀ N u v w)
    (hnb : ∀ u v w, 8 * (Np b u v w : ℤ) = npC εb 3 u v w) (τ₀ ξ₀ r : ℤ) (hτ : tauW s = τ₀)
    (hξ : 4 * sigQ q s - tauW s = ξ₀) (hr : 3 * r = 4 * sigQ b qt3 - 1324) (k : ℕ) :
    IsQForm (qk q b k) ∧ qk q b k 0 = 0 ∧ sk s k 0 = 0 ∧ tauW (sk s k) = τ₀ * 1324 ^ k ∧
      4 * sigQ (qk q b k) (sk s k) - tauW (sk s k) = ξ₀ * r ^ k ∧
      ∀ u v w, 8 * (Np (qk q b k) u v w : ℤ) = npC (ε₀ * εb ^ k) (dk N k) u v w := by
  induction k with
  | zero =>
    refine ⟨hq, hq0, hs0, by rw [pow_zero, mul_one]; exact hτ, by rw [pow_zero, mul_one]; exact hξ, by simpa [qk, dk] using hnq⟩
  | succ k ih =>
    obtain ⟨iq, iq0, is0, iτ, iξ, inp⟩ := ih
    have hx := xi_join (qk q b k) b iq hb iq0 hb0 (sk s k) qt3 is0 qt3_zero
    have ht := tau_mul (sk s k) qt3 is0 qt3_zero
    rw [tau_qt3] at hx ht
    refine ⟨isQForm_qjoin iq hb, qjoin_zero iq0 hb0, sjoin_zero is0 qt3_zero, ?_, ?_, ?_⟩
    · show tauW (sjoin (sk s k) qt3) = _
      rw [ht, iτ, pow_succ]; ring
    · show 4 * sigQ (qjoin (qk q b k) b) (sjoin (sk s k) qt3) - tauW (sjoin (sk s k) qt3) = _
      rw [iξ, ← hr] at hx
      rw [pow_succ]
      linarith
    · intro u v w
      have := npC_join (qk q b k) b _ _ _ _ inp hnb u v w
      show 8 * (Np (qjoin (qk q b k) b) u v w : ℤ) = _
      rw [this, pow_succ, mul_assoc]; rfl

theorem fam_type (q : V N → F) (b : V 3 → F) (c : V N) (cb : V 3) (hc : HasC q c) (hcb : HasC b cb)
    (k : ℕ) : HasC (qk q b k) (ck c cb k) ∧ qplus (ck c cb k) = qplus c + (k : F) * qplus cb := by
  induction k with
  | zero => exact ⟨hc, by show qplus c = qplus c + ((0 : ℕ) : F) * qplus cb; simp⟩
  | succ k ih =>
    refine ⟨hasC_qjoin ih.1 hcb, ?_⟩
    show qplus (joinV (ck c cb k) cb) = _
    rw [qplus_joinV, ih.2]; push_cast; ring

theorem fam_deg (q : V N → F) (b : V 3 → F) (s : V N → F) (hq : IsQForm q) (hq0 : q 0 = 0)
    (hs0 : s 0 = 0) (hb : IsQForm b) (hb0 : b 0 = 0) (ε₀ εb : ℤ)
    (hnq : ∀ u v w, 8 * (Np q u v w : ℤ) = npC ε₀ N u v w)
    (hnb : ∀ u v w, 8 * (Np b u v w : ℤ) = npC εb 3 u v w) (τ₀ ξ₀ r : ℤ) (hτ : tauW s = τ₀)
    (hξ : 4 * sigQ q s - tauW s = ξ₀) (hr : 3 * r = 4 * sigQ b qt3 - 1324) (k : ℕ) :
    96 * ((configX (Xq (qk q b k)) (zero_not_mem_Xq _)).deg : ℤ) ≤
      npC (ε₀ * εb ^ k) (dk N k) 0 0 0 - 2 * τ₀ * 1324 ^ k - 2 * ξ₀ * r ^ k := by
  obtain ⟨iq, iq0, -, iτ, iξ, inp⟩ := fam_data q b s hq hq0 hs0 hb hb0 ε₀ εb hnq hnb τ₀ ξ₀ r hτ hξ hr k
  have h := deg_Xq_le_np (qk q b k) (sk s k) iq iq0
  have h8 := inp 0 0 0
  linarith

/-! ### from a family to the standard quadrics -/

theorem QPs_eq_secQ (n : ℕ) : QPs n = secQ (qplus : V n → F) ⊤ := by
  ext x; simp [QPs, mem_secQ]

theorem QMs_eq_secQ (M : ℕ) :
    QMs M = secQ (fun x => qplus x + omega (Yv (0 : Fin (M + 1))) x) ⊤ := by
  ext x; simp only [QMs, mem_secQ, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_top]
  rw [qminus_eq]; rfl

theorem npC000 (ε : ℤ) (n : ℕ) : npC ε n 0 0 0 = 16 ^ n + 3 * ε * 8 ^ n + 4 * 4 ^ n := by
  simp [npC, s1, s2]; ring

section fam
variable (q : V N → F) (b : V 3 → F) (s : V N → F) (hq : IsQForm q) (hq0 : q 0 = 0)
    (hs0 : s 0 = 0) (hb : IsQForm b) (hb0 : b 0 = 0) (ε₀ εb : ℤ)
    (hnq : ∀ u v w, 8 * (Np q u v w : ℤ) = npC ε₀ N u v w)
    (hnb : ∀ u v w, 8 * (Np b u v w : ℤ) = npC εb 3 u v w) (τ₀ ξ₀ r : ℤ) (hτ : tauW s = τ₀)
    (hξ : 4 * sigQ q s - tauW s = ξ₀) (hr : 3 * r = 4 * sigQ b qt3 - 1324)
    (c : V N) (cb : V 3) (hc : HasC q c) (hcb : HasC b cb)
include hq hq0 hs0 hb hb0 hnq hnb hτ hξ hr hc hcb

theorem famQP (k : ℕ) (ht : qplus c + (k : F) * qplus cb = 0) (n : ℕ) (hn : dk N k = n) :
    96 * ((configX (QPs n) (zero_notin_QPs n)).deg : ℤ) ≤
      npC (ε₀ * εb ^ k) n 0 0 0 - 2 * τ₀ * 1324 ^ k - 2 * ξ₀ * r ^ k := by
  subst hn
  have h := fam_deg q b s hq hq0 hs0 hb hb0 ε₀ εb hnq hnb τ₀ ξ₀ r hτ hξ hr k
  obtain ⟨hC, hP⟩ := fam_type q b c cb hc hcb k
  rw [← hP] at ht
  have e : (configX (QPs (dk N k)) (zero_notin_QPs _)).deg =
      (configX (Xq (qk q b k)) (zero_not_mem_Xq _)).deg := by
    rw [configX_deg_congr (QPs_eq_secQ _) _ (zero_not_mem_secQ _ ⊤),
      configX_deg_congr (Xq_eq_secQ _) _ (zero_not_mem_secQ _ ⊤), secQ_congr hC]
    exact (deg_secQ_shift qplus_isQuad ht).symm
  rw [e]; exact h

theorem famQM_gen (k : ℕ) (ht : qplus c + (k : F) * qplus cb = 1) (n : ℕ) (hn : dk N k = n)
    (c₀ : V n) (hc₀ : qplus c₀ = 1) :
    96 * ((configX (secQ (fun x => qplus x + omega c₀ x) ⊤) (zero_not_mem_secQ _ ⊤)).deg : ℤ) ≤
      npC (ε₀ * εb ^ k) n 0 0 0 - 2 * τ₀ * 1324 ^ k - 2 * ξ₀ * r ^ k := by
  subst hn
  have h := fam_deg q b s hq hq0 hs0 hb hb0 ε₀ εb hnq hnb τ₀ ξ₀ r hτ hξ hr k
  obtain ⟨hC, hP⟩ := fam_type q b c cb hc hcb k
  rw [← hP] at ht
  have e := deg_Xq_type (qk q b k) (ck c cb k) hC c₀ hc₀
  rw [if_neg (by rw [ht]; decide)] at e
  rw [← e]; exact h

theorem famQM (k : ℕ) (ht : qplus c + (k : F) * qplus cb = 1) (M : ℕ) (hn : dk N k = M + 1) :
    96 * ((configX (QMs M) (zero_notin_QMs (N := M))).deg : ℤ) ≤
      npC (ε₀ * εb ^ k) (M + 1) 0 0 0 - 2 * τ₀ * 1324 ^ k - 2 * ξ₀ * r ^ k := by
  have h := famQM_gen q b s hq hq0 hs0 hb hb0 ε₀ εb hnq hnb τ₀ ξ₀ r hτ hξ hr c cb hc hcb k ht
    (M + 1) hn (Yv 0) (qplus_Yv 0)
  rwa [configX_deg_congr (QMs_eq_secQ M) _ (zero_not_mem_secQ _ ⊤)]

end fam

/-! ### closed-form corollaries -/

theorem F2j (j : ℕ) : ((2 * j : ℕ) : F) = 0 := by
  rw [Nat.cast_mul, show ((2 : ℕ) : F) = 0 by decide, zero_mul]

theorem F2j1 (j : ℕ) : ((2 * j + 1 : ℕ) : F) = 1 := by
  rw [Nat.cast_add, F2j, zero_add, Nat.cast_one]

/-- Q⁺ on `3k+3` qubits. -/
theorem QPs_fam3 (k : ℕ) :
    96 * ((configX (QPs (3 * k + 3)) (zero_notin_QPs _)).deg : ℤ) ≤
      16 ^ (3 * k + 3) + 3 * 8 ^ (3 * k + 3) + 4 * 4 ^ (3 * k + 3) - 2 * 1324 ^ (k + 1)
        - 6 * 204 ^ (k + 1) := by
  have h := famQP (qplus (n := 3)) (qplus (n := 3)) qt3 isQForm_qplus qplus_zero' qt3_zero
    isQForm_qplus qplus_zero' 1 1 np_h3C np_h3C 1324 612 204 tau_qt3
    (by rw [sig_h3, tau_qt3]; norm_num) (by rw [sig_h3]; norm_num) 0 0 hasC_qplus hasC_qplus k
    (by simp [qplus_zero']) (3 * k + 3) (by rw [dk_eq]; ring)
  rw [npC000] at h; refine le_of_le_of_eq h ?_; ring

/-- Q⁺ on `3k+4` qubits. -/
theorem QPs_fam4 (k : ℕ) :
    96 * ((configX (QPs (3 * k + 4)) (zero_notin_QPs _)).deg : ℤ) ≤
      16 ^ (3 * k + 4) + 3 * 8 ^ (3 * k + 4) + 4 * 4 ^ (3 * k + 4) - 27992 * 1324 ^ k
        - 20616 * 204 ^ k := by
  have h := famQP (qplus (n := 4)) (qplus (n := 3)) qhi isQForm_qplus qplus_zero' qhi_zero
    isQForm_qplus qplus_zero' 1 1 np_h4C np_h3C 13996 10308 204 tau_qhi
    (by rw [sig_hhi, tau_qhi]; norm_num) (by rw [sig_h3]; norm_num) 0 0 hasC_qplus hasC_qplus k
    (by simp [qplus_zero']) (3 * k + 4) (by rw [dk_eq]; ring)
  rw [npC000] at h; refine le_of_le_of_eq h ?_; ring

/-- Q⁺ on `3k+8` qubits. -/
theorem QPs_fam8 (k : ℕ) :
    96 * ((configX (QPs (3 * k + 8)) (zero_notin_QPs _)).deg : ℤ) ≤
      16 ^ (3 * k + 8) + 3 * 8 ^ (3 * k + 8) + 4 * 4 ^ (3 * k + 8) - 391776032 * 1324 ^ k
        - 70836576 * 204 ^ k := by
  have hx := xi_join (qplus (n := 4)) (qplus (n := 4)) isQForm_qplus isQForm_qplus qplus_zero'
    qplus_zero' qhi qhi qhi_zero qhi_zero
  rw [sig_hhi, tau_qhi] at hx
  have h := famQP (qjoin (qplus (n := 4)) (qplus (n := 4))) (qplus (n := 3)) (sjoin qhi qhi)
    (isQForm_qjoin isQForm_qplus isQForm_qplus) (qjoin_zero qplus_zero' qplus_zero')
    (sjoin_zero qhi_zero qhi_zero) isQForm_qplus qplus_zero' 1 1
    (fun u v w => by rw [npC_join _ _ 1 1 4 4 np_h4C np_h4C u v w]; norm_num) np_h3C
    195888016 35418288 204 (by rw [tau_mul _ _ qhi_zero qhi_zero, tau_qhi]; norm_num)
    (by norm_num at hx; omega) (by rw [sig_h3]; norm_num) (joinV 0 0) 0
    (hasC_qjoin hasC_qplus hasC_qplus) hasC_qplus k
    (by rw [joinV_zero]; simp [qplus_zero']) (3 * k + 8) (by rw [dk_eq]; ring)
  rw [npC000] at h; refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+3` qubits (`QMs (6j+2)`). -/
theorem QMs_fam1 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 2)) (zero_notin_QMs (N := 6 * j + 2))).deg : ℤ) ≤
      16 ^ (6 * j + 3) - 3 * 8 ^ (6 * j + 3) + 4 * 4 ^ (6 * j + 3) - 2648 * 1752976 ^ j
        + 696 * 13456 ^ j := by
  have h := famQM (qmi (0 : Fin 3)) (qmi (0 : Fin 3)) qt3 (isQForm_qmi 0) (qmi_zero 0) qt3_zero
    (isQForm_qmi 0) (qmi_zero 0) (-1) (-1) np_e3C np_e3C 1324 (-348) (-116) tau_qt3
    (by rw [sig_e3, tau_qt3]; norm_num) (by rw [sig_e3]; norm_num) (Yv 0) (Yv 0)
    (hasC_qmi 0) (hasC_qmi 0) (2 * j) (by rw [qplus_Yv, F2j]; simp) (6 * j + 2)
    (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+6` qubits (`QMs (6j+5)`). -/
theorem QMs_fam2 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 5)) (zero_notin_QMs (N := 6 * j + 5))).deg : ℤ) ≤
      16 ^ (6 * j + 6) - 3 * 8 ^ (6 * j + 6) + 4 * 4 ^ (6 * j + 6) - 3505952 * 1752976 ^ j
        + 141984 * 13456 ^ j := by
  have h := famQM (qplus (n := 3)) (qmi (0 : Fin 3)) qt3 isQForm_qplus qplus_zero' qt3_zero
    (isQForm_qmi 0) (qmi_zero 0) 1 (-1) np_h3C np_e3C 1324 612 (-116) tau_qt3
    (by rw [sig_h3, tau_qt3]; norm_num) (by rw [sig_e3]; norm_num) 0 (Yv 0)
    hasC_qplus (hasC_qmi 0) (2 * j + 1) (by rw [qplus_Yv, F2j1, qplus_zero']; simp) (6 * j + 5)
    (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+4` qubits (`QMs (6j+3)`). -/
theorem QMs_fam3 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 3)) (zero_notin_QMs (N := 6 * j + 3))).deg : ℤ) ≤
      16 ^ (6 * j + 4) - 3 * 8 ^ (6 * j + 4) + 4 * 4 ^ (6 * j + 4) - 27992 * 1752976 ^ j
        + 3960 * 13456 ^ j := by
  have h := famQM (qmi (0 : Fin 4)) (qmi (0 : Fin 3)) qt4 (isQForm_qmi 0) (qmi_zero 0) qt4_zero
    (isQForm_qmi 0) (qmi_zero 0) (-1) (-1) np_e4C np_e3C 13996 (-1980) (-116) tau_qt4
    (by rw [sig_e4, tau_qt4]; norm_num) (by rw [sig_e3]; norm_num) (Yv 0) (Yv 0)
    (hasC_qmi 0) (hasC_qmi 0) (2 * j) (by rw [qplus_Yv, F2j]; simp) (6 * j + 3)
    (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+7` qubits (`QMs (6j+6)`). -/
theorem QMs_fam4 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 6)) (zero_notin_QMs (N := 6 * j + 6))).deg : ℤ) ≤
      16 ^ (6 * j + 7) - 3 * 8 ^ (6 * j + 7) + 4 * 4 ^ (6 * j + 7) - 37061408 * 1752976 ^ j
        + 609696 * 13456 ^ j := by
  have h := famQM (qplus (n := 4)) (qmi (0 : Fin 3)) qlo isQForm_qplus qplus_zero' qlo_zero
    (isQForm_qmi 0) (qmi_zero 0) 1 (-1) np_h4C np_e3C 13996 2628 (-116) tau_qlo
    (by rw [sig_hlo, tau_qlo]; norm_num) (by rw [sig_e3]; norm_num) 0 (Yv 0)
    hasC_qplus (hasC_qmi 0) (2 * j + 1) (by rw [qplus_Yv, F2j1, qplus_zero']; simp) (6 * j + 6)
    (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+8` qubits (`QMs (6j+7)`). -/
theorem QMs_fam5 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 7)) (zero_notin_QMs (N := 6 * j + 7))).deg : ℤ) ≤
      16 ^ (6 * j + 8) - 3 * 8 ^ (6 * j + 8) + 4 * 4 ^ (6 * j + 8) - 391776032 * 1752976 ^ j
        + 3468960 * 13456 ^ j := by
  have hx := xi_join (qmi (0 : Fin 4)) (qplus (n := 4)) (isQForm_qmi 0) isQForm_qplus
    (qmi_zero 0) qplus_zero' qt4 qlo qt4_zero qlo_zero
  rw [sig_e4, tau_qt4, sig_hlo, tau_qlo] at hx
  have h := famQM (qjoin (qmi (0 : Fin 4)) (qplus (n := 4))) (qmi (0 : Fin 3)) (sjoin qt4 qlo)
    (isQForm_qjoin (isQForm_qmi 0) isQForm_qplus) (qjoin_zero (qmi_zero 0) qplus_zero')
    (sjoin_zero qt4_zero qlo_zero) (isQForm_qmi 0) (qmi_zero 0) (-1) (-1)
    (fun u v w => by rw [npC_join _ _ (-1) 1 4 4 np_e4C np_h4C u v w]; norm_num) np_e3C
    195888016 (-1734480) (-116) (by rw [tau_mul _ _ qt4_zero qlo_zero, tau_qt4, tau_qlo]; norm_num)
    (by norm_num at hx; omega) (by rw [sig_e3]; norm_num) (joinV (Yv 0) 0) (Yv 0)
    (hasC_qjoin (hasC_qmi 0) hasC_qplus) (hasC_qmi 0) (2 * j)
    (by rw [qplus_joinV, qplus_Yv, qplus_zero', F2j]; simp) (6 * j + 7) (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring

/-- Q⁻ on `6j+11` qubits (`QMs (6j+10)`). -/
theorem QMs_fam6 (j : ℕ) :
    96 * ((configX (QMs (6 * j + 10)) (zero_notin_QMs (N := 6 * j + 10))).deg : ℤ) ≤
      16 ^ (6 * j + 11) - 3 * 8 ^ (6 * j + 11) + 4 * 4 ^ (6 * j + 11)
        - 518711466368 * 1752976 ^ j + 303177600 * 13456 ^ j := by
  have hx := xi_join (qmi (0 : Fin 4)) (qmi (0 : Fin 4)) (isQForm_qmi 0) (isQForm_qmi 0)
    (qmi_zero 0) (qmi_zero 0) qt4 qt4 qt4_zero qt4_zero
  rw [sig_e4, tau_qt4] at hx
  have h := famQM (qjoin (qmi (0 : Fin 4)) (qmi (0 : Fin 4))) (qmi (0 : Fin 3)) (sjoin qt4 qt4)
    (isQForm_qjoin (isQForm_qmi 0) (isQForm_qmi 0)) (qjoin_zero (qmi_zero 0) (qmi_zero 0))
    (sjoin_zero qt4_zero qt4_zero) (isQForm_qmi 0) (qmi_zero 0) 1 (-1)
    (fun u v w => by rw [npC_join _ _ (-1) (-1) 4 4 np_e4C np_e4C u v w]; norm_num) np_e3C
    195888016 1306800 (-116) (by rw [tau_mul _ _ qt4_zero qt4_zero, tau_qt4]; norm_num)
    (by norm_num at hx; omega) (by rw [sig_e3]; norm_num) (joinV (Yv 0) (Yv 0)) (Yv 0)
    (hasC_qjoin (hasC_qmi 0) (hasC_qmi 0)) (hasC_qmi 0) (2 * j + 1)
    (by rw [qplus_joinV, qplus_Yv, qplus_Yv, F2j1]; decide) (6 * j + 10) (by rw [dk_eq]; ring)
  rw [npC000] at h
  simp only [pow_succ _ (2 * j), pow_mul, neg_one_sq, one_pow] at h
  refine le_of_le_of_eq h ?_; ring


/-! ### concrete values -/

theorem QMs5_le_fam : (configX (QMs 5) (zero_notin_QMs (N := 5))).deg ≤ 131700 := by
  have h : 96 * ((configX (QMs 5) (zero_notin_QMs (N := 5))).deg : ℤ) ≤ _ := QMs_fam2 0
  generalize (configX (QMs 5) (zero_notin_QMs (N := 5))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs6_le_fam : (configX (QMs 6) (zero_notin_QMs (N := 6))).deg ≤ 2351644 := by
  have h : 96 * ((configX (QMs 6) (zero_notin_QMs (N := 6))).deg : ℤ) ≤ _ := QMs_fam4 0
  generalize (configX (QMs 6) (zero_notin_QMs (N := 6))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs7_le_fam : (configX (QMs 7) (zero_notin_QMs (N := 7))).deg ≤ 40172820 := by
  have h : 96 * ((configX (QMs 7) (zero_notin_QMs (N := 7))).deg : ℤ) ≤ _ := QMs_fam5 0
  generalize (configX (QMs 7) (zero_notin_QMs (N := 7))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs8_le_fam : (configX (QMs 8) (zero_notin_QMs (N := 8))).deg ≤ 663389136 := by
  have h : 96 * ((configX (QMs 8) (zero_notin_QMs (N := 8))).deg : ℤ) ≤ _ := QMs_fam1 1
  generalize (configX (QMs 8) (zero_notin_QMs (N := 8))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs9_le_fam : (configX (QMs 9) (zero_notin_QMs (N := 9))).deg ≤ 10909151856 := by
  have h : 96 * ((configX (QMs 9) (zero_notin_QMs (N := 9))).deg : ℤ) ≤ _ := QMs_fam3 1
  generalize (configX (QMs 9) (zero_notin_QMs (N := 9))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs10_le_fam : (configX (QMs 10) (zero_notin_QMs (N := 10))).deg ≤ 177583590928 := by
  have h : 96 * ((configX (QMs 10) (zero_notin_QMs (N := 10))).deg : ℤ) ≤ _ := QMs_fam6 0
  generalize (configX (QMs 10) (zero_notin_QMs (N := 10))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs11_le_fam : (configX (QMs 11) (zero_notin_QMs (N := 11))).deg ≤ 2865884856384 := by
  have h : 96 * ((configX (QMs 11) (zero_notin_QMs (N := 11))).deg : ℤ) ≤ _ := QMs_fam2 1
  generalize (configX (QMs 11) (zero_notin_QMs (N := 11))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs12_le_fam : (configX (QMs 12) (zero_notin_QMs (N := 12))).deg ≤ 46218657017536 := by
  have h : 96 * ((configX (QMs 12) (zero_notin_QMs (N := 12))).deg : ℤ) ≤ _ := QMs_fam4 1
  generalize (configX (QMs 12) (zero_notin_QMs (N := 12))).deg = d at h ⊢
  norm_num at h; omega

theorem QMs13_le_fam : (configX (QMs 13) (zero_notin_QMs (N := 13))).deg ≤ 743309100718656 := by
  have h : 96 * ((configX (QMs 13) (zero_notin_QMs (N := 13))).deg : ℤ) ≤ _ := QMs_fam5 1
  generalize (configX (QMs 13) (zero_notin_QMs (N := 13))).deg = d at h ⊢
  norm_num at h; omega

theorem QPs6_le_fam : (configX (QPs 6) (zero_notin_QPs 6)).deg ≤ 144004 := by
  have h : 96 * ((configX (QPs 6) (zero_notin_QPs 6)).deg : ℤ) ≤ _ := QPs_fam3 1
  generalize (configX (QPs 6) (zero_notin_QPs 6)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs7_le_fam : (configX (QPs 7) (zero_notin_QPs 7)).deg ≤ 2432556 := by
  have h : 96 * ((configX (QPs 7) (zero_notin_QPs 7)).deg : ℤ) ≤ _ := QPs_fam4 1
  generalize (configX (QPs 7) (zero_notin_QPs 7)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs8_le_fam : (configX (QPs 8) (zero_notin_QPs 8)).deg ≤ 40447380 := by
  have h : 96 * ((configX (QPs 8) (zero_notin_QPs 8)).deg : ℤ) ≤ _ := QPs_fam8 0
  generalize (configX (QPs 8) (zero_notin_QPs 8)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs9_le_fam : (configX (QPs 9) (zero_notin_QPs 9)).deg ≤ 671149584 := by
  have h : 96 * ((configX (QPs 9) (zero_notin_QPs 9)).deg : ℤ) ≤ _ := QPs_fam3 2
  generalize (configX (QPs 9) (zero_notin_QPs 9)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs10_le_fam : (configX (QPs 10) (zero_notin_QPs 10)).deg ≤ 10966768624 := by
  have h : 96 * ((configX (QPs 10) (zero_notin_QPs 10)).deg : ℤ) ≤ _ := QPs_fam4 2
  generalize (configX (QPs 10) (zero_notin_QPs 10)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs11_le_fam : (configX (QPs 11) (zero_notin_QPs 11)).deg ≤ 177966776016 := by
  have h : 96 * ((configX (QPs 11) (zero_notin_QPs 11)).deg : ℤ) ≤ _ := QPs_fam8 1
  generalize (configX (QPs 11) (zero_notin_QPs 11)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs12_le_fam : (configX (QPs 12) (zero_notin_QPs 12)).deg ≤ 2870051679040 := by
  have h : 96 * ((configX (QPs 12) (zero_notin_QPs 12)).deg : ℤ) ≤ _ := QPs_fam3 3
  generalize (configX (QPs 12) (zero_notin_QPs 12)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs13_le_fam : (configX (QPs 13) (zero_notin_QPs 13)).deg ≤ 46251108141504 := by
  have h : 96 * ((configX (QPs 13) (zero_notin_QPs 13)).deg : ℤ) ≤ _ := QPs_fam4 3
  generalize (configX (QPs 13) (zero_notin_QPs 13)).deg = d at h ⊢
  norm_num at h; omega

theorem QPs14_le_fam : (configX (QPs 14) (zero_notin_QPs 14)).deg ≤ 743552784737344 := by
  have h : 96 * ((configX (QPs 14) (zero_notin_QPs 14)).deg : ℤ) ≤ _ := QPs_fam8 2
  generalize (configX (QPs 14) (zero_notin_QPs 14)).deg = d at h ⊢
  norm_num at h; omega

end PauliCtx.SectionSquare
