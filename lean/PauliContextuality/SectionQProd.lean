/-
SectionQProd.lean — product assignments on quadrics.

For a quadratic form `q` polarising to ω (`IsQForm q`) and an assignment `s` with `s 0 = 0`, put
  S = Σ_{q(a)=0} (−1)^{s a} P_a   (identity included),   T = Σ_{q(a)=1} (−1)^{s a} P_a,
so that `m_h = S + T`.  Then tr T³ = tr S²T = 0, and for the joined form q₁ ⊕ q₂ the singular part is
S₁⊗S₂ + T₁⊗T₂.  With σ(s,q) := tr S³/2^N (= 1 + 3|X_q| + 6|L(X_q)| − 12|V(s)|) and τ(s) = tr m_h³/2^N:
  **3 σ(s₁⊗s₂, q₁⊕q₂) = 3 σ₁σ₂ + (τ₁ − σ₁)(τ₂ − σ₂)**                         (`sig_join`)
and the number of singular points is multiplicative in the same way (`zeros_join`).
-/
import PauliContextuality.Tensor

open Matrix Complex

namespace PauliCtx.Spectral

open Config

variable {N : ℕ}

/-- `q` polarises to the symplectic form -/
def IsQForm (q : V N → F) : Prop := ∀ a b, q (a + b) = q a + q b + omega a b

/-- the weight `h` restricted to `{q = t}` -/
def wq (q : V N → F) (t : F) (h : V N → ℤ) : V N → ℤ := fun a => if q a = t then h a else 0

theorem mh_add (u v : V N → ℤ) : mh (u + v) = mh u + mh v := by
  unfold mh; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [add_smul]

theorem F_two (x : F) : x = 0 ∨ x = 1 := by revert x; decide

theorem wq_split (q : V N → F) (h : V N → ℤ) : h = wq q 0 h + wq q 1 h := by
  funext a; simp only [wq, Pi.add_apply]
  rcases F_two (q a) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem mh_split (q : V N → F) (h : V N → ℤ) : mh h = mh (wq q 0 h) + mh (wq q 1 h) := by
  rw [← mh_add, ← wq_split]

/-- three-weight trace formula -/
theorem trace_mh3 (u v w : V N → ℤ) :
    (mh u * mh v * mh w).trace =
      2 ^ N * ∑ a, ∑ b, (u a : ℂ) * v b * w (a + b) * iPow (ph a b) := by
  unfold mh
  rw [Finset.sum_mul_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, trace_sum]
  simp_rw [smul_mul_smul_comm, trace_smul, trace_pauli_mul3, smul_eq_mul]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

/-- if the symmetric weight vanishes on commuting pairs, the cube-type trace vanishes -/
theorem trace_mh3_zero (u w : V N → ℤ)
    (hz : ∀ a b, omega a b = 0 → u a * u b * w (a + b) = 0) :
    (mh u * mh u * mh w).trace = 0 := by
  rw [trace_mh3]
  have := sum_ph_symm Finset.univ (fun a b => (u a : ℂ) * u b * w (a + b))
    (fun a b => by rw [add_comm b a]; ring)
  rw [this]
  have : ∀ a b, (if omega a b = 0 then (u a : ℂ) * u b * w (a + b) * iPow (ph a b) else 0) = 0 := by
    intro a b
    split_ifs with h
    · have h' : ((u a * u b * w (a + b) : ℤ) : ℂ) = 0 := by rw [hz a b h]; simp
      push_cast at h'; rw [h']; ring
    · rfl
  simp [this]

theorem trace_T3 (q : V N → F) (hq : IsQForm q) (h : V N → ℤ) :
    (mh (wq q 1 h) * mh (wq q 1 h) * mh (wq q 1 h)).trace = 0 := by
  refine trace_mh3_zero _ _ fun a b hab => ?_
  simp only [wq]
  by_cases ha : q a = 1
  · by_cases hb : q b = 1
    · have : q (a + b) = 0 := by rw [hq, ha, hb, hab]; decide
      simp [this]
    · simp [hb]
  · simp [ha]

theorem trace_SST (q : V N → F) (hq : IsQForm q) (h : V N → ℤ) :
    (mh (wq q 0 h) * mh (wq q 0 h) * mh (wq q 1 h)).trace = 0 := by
  refine trace_mh3_zero _ _ fun a b hab => ?_
  simp only [wq]
  by_cases ha : q a = 0
  · by_cases hb : q b = 0
    · have : q (a + b) = 0 := by rw [hq, ha, hb, hab]; decide
      simp [this]
    · simp [hb]
  · simp [ha]

/-- the singular points of `q` -/
def Xq (q : V N → F) : Finset (V N) := Finset.univ.filter (fun a => a ≠ 0 ∧ q a = 0)

theorem zero_not_mem_Xq (q : V N → F) : (0 : V N) ∉ Xq q := by simp [Xq]

/-- σ(s, q) = 1 + 3|X_q| + 6|L| − 12|V(s)| -/
noncomputable def sigQ (q : V N → F) (s : V N → F) : ℤ :=
  1 + 3 * (Xq q).card + 6 * (configX (Xq q) (zero_not_mem_Xq q)).lines.card
    - 12 * ((configX (Xq q) (zero_not_mem_Xq q)).violated s).card

theorem mhS_eq (q : V N → F) (hq0 : q 0 = 0) (s : V N → F) (hs : s 0 = 0) :
    mh (wq q 0 (gOf s)) = 1 + Mg (Xq q) (gOf s) := by
  unfold mh Mg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V N))]
  simp only [wq, hq0, if_true, gOf, hs, pm, P_zero]
  congr 1
  · simp
  · rw [Xq, Finset.sum_filter]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : V N))]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    by_cases h : q a = 0 <;> simp [h, ha0]

theorem trace_S3 (q : V N → F) (hq0 : q 0 = 0) (s : V N → F) (hs : s 0 = 0) :
    (mh (wq q 0 (gOf s)) * mh (wq q 0 (gOf s)) * mh (wq q 0 (gOf s))).trace
      = 2 ^ N * (sigQ q s : ℂ) := by
  rw [mhS_eq q hq0 s hs]
  set M := Mg (Xq q) (gOf s)
  have e : (1 + M) * (1 + M) * (1 + M) = 1 + (M + M + M) + (M * M + M * M + M * M) + M * M * M := by
    noncomm_ring
  have h3 := trace_cube_viol (Xq q) (zero_not_mem_Xq q) s
  have h2 := trace_Mg_sq (Xq q) (gOf s) (gOf_pm s)
  have h1 := trace_Mg (Xq q) (zero_not_mem_Xq q) (gOf s)
  rw [e, trace_add, trace_add, trace_add, trace_add, trace_add, trace_add, trace_add, trace_one,
    h1, h2, h3]
  rw [show (Fintype.card (Bas N) : ℂ) = 2 ^ N from card_bas]
  unfold sigQ
  push_cast
  ring


/-! ### the block relation  τ = σ + 3·tr(S T T)/2^N -/

theorem trace_A3 (q : V N → F) (hq : IsQForm q) (h : V N → ℤ) :
    (mh h * mh h * mh h).trace =
      (mh (wq q 0 h) * mh (wq q 0 h) * mh (wq q 0 h)).trace
        + 3 * (mh (wq q 0 h) * mh (wq q 1 h) * mh (wq q 1 h)).trace := by
  rw [mh_split q h]
  set S := mh (wq q 0 h); set T := mh (wq q 1 h)
  have e : (S + T) * (S + T) * (S + T) = S * S * S + (S * S * T + S * T * S + T * S * S)
      + (S * T * T + T * S * T + T * T * S) + T * T * T := by noncomm_ring
  have z1 := trace_SST q hq h
  have z2 := trace_T3 q hq h
  have c1 : (S * T * S).trace = (S * S * T).trace := by rw [trace_mul_cycle]
  have c2 : (T * S * S).trace = (S * S * T).trace := by rw [trace_mul_cycle, trace_mul_cycle]
  have c3 : (T * S * T).trace = (S * T * T).trace := by rw [trace_mul_cycle, trace_mul_cycle]
  have c4 : (T * T * S).trace = (S * T * T).trace := by rw [trace_mul_cycle]
  rw [e]; simp only [trace_add]
  rw [c1, c2, c3, c4]
  change _ + ((S * S * T).trace + _ + _) + _ + (T * T * T).trace = _
  rw [z1, z2]; ring

/-! ### joining two quadratic forms -/

section Join

variable {N₁ N₂ : ℕ}

/-- `q₁ ⊕ q₂` along the qubit split -/
def qjoin (q₁ : V N₁ → F) (q₂ : V N₂ → F) : V (N₁ + N₂) → F :=
  fun a => q₁ (joinE.symm a).1 + q₂ (joinE.symm a).2

theorem qjoin_joinV (q₁ : V N₁ → F) (q₂ : V N₂ → F) (a₁ : V N₁) (a₂ : V N₂) :
    qjoin q₁ q₂ (joinV a₁ a₂) = q₁ a₁ + q₂ a₂ := by
  simp [qjoin, joinE_symm_joinV]

theorem qjoin_zero {q₁ : V N₁ → F} {q₂ : V N₂ → F} (h₁ : q₁ 0 = 0) (h₂ : q₂ 0 = 0) :
    qjoin q₁ q₂ 0 = 0 := by
  rw [← joinV_zero, qjoin_joinV, h₁, h₂, add_zero]

theorem wq_join (q₁ : V N₁ → F) (q₂ : V N₂ → F) (h₁ : V N₁ → ℤ) (h₂ : V N₂ → ℤ) :
    wq (qjoin q₁ q₂) 0 (hjoin h₁ h₂) =
      hjoin (wq q₁ 0 h₁) (wq q₂ 0 h₂) + hjoin (wq q₁ 1 h₁) (wq q₂ 1 h₂) := by
  funext a
  simp only [wq, hjoin, qjoin, Pi.add_apply]
  rcases F_two (q₁ (joinE.symm a).1) with e1 | e1 <;>
  rcases F_two (q₂ (joinE.symm a).2) with e2 | e2 <;> simp [e1, e2, show (1 : F) + 1 = 0 from by decide]

/-- **product rule for quadrics.** -/
theorem sig_join (q₁ : V N₁ → F) (q₂ : V N₂ → F) (hq₁ : IsQForm q₁) (hq₂ : IsQForm q₂)
    (h₁ : q₁ 0 = 0) (h₂ : q₂ 0 = 0) (s₁ : V N₁ → F) (s₂ : V N₂ → F) (hs₁ : s₁ 0 = 0) (hs₂ : s₂ 0 = 0) :
    3 * sigQ (qjoin q₁ q₂) (sjoin s₁ s₂) =
      3 * sigQ q₁ s₁ * sigQ q₂ s₂ + (tauW s₁ - sigQ q₁ s₁) * (tauW s₂ - sigQ q₂ s₂) := by
  set S₁ := mh (wq q₁ 0 (gOf s₁)); set T₁ := mh (wq q₁ 1 (gOf s₁))
  set S₂ := mh (wq q₂ 0 (gOf s₂)); set T₂ := mh (wq q₂ 1 (gOf s₂))
  set U := mh (hjoin (wq q₁ 0 (gOf s₁)) (wq q₂ 0 (gOf s₂)))
  set W := mh (hjoin (wq q₁ 1 (gOf s₁)) (wq q₂ 1 (gOf s₂)))
  have hU : IsProd U S₁ S₂ := mh_join _ _
  have hW : IsProd W T₁ T₂ := mh_join _ _
  have hS : mh (wq (qjoin q₁ q₂) 0 (gOf (sjoin s₁ s₂))) = U + W := by
    rw [gOf_sjoin, wq_join, mh_add]
  have tj := trace_S3 (qjoin q₁ q₂) (qjoin_zero h₁ h₂) (sjoin s₁ s₂) (sjoin_zero hs₁ hs₂)
  rw [hS] at tj
  have e : (U + W) * (U + W) * (U + W) = U * U * U + U * U * W + U * W * U + W * U * U
      + U * W * W + W * U * W + W * W * U + W * W * W := by noncomm_ring
  rw [e] at tj; simp only [trace_add] at tj
  rw [((hU.mul hU).mul hU).trace, ((hU.mul hU).mul hW).trace, ((hU.mul hW).mul hU).trace,
    ((hW.mul hU).mul hU).trace, ((hU.mul hW).mul hW).trace, ((hW.mul hU).mul hW).trace,
    ((hW.mul hW).mul hU).trace, ((hW.mul hW).mul hW).trace] at tj
  have z1 := trace_SST q₁ hq₁ (gOf s₁)
  have z2 := trace_T3 q₁ hq₁ (gOf s₁)
  have c1 : (S₁ * T₁ * S₁).trace = (S₁ * S₁ * T₁).trace := by rw [trace_mul_cycle]
  have c2 : (T₁ * S₁ * S₁).trace = (S₁ * S₁ * T₁).trace := by rw [trace_mul_cycle, trace_mul_cycle]
  have c3 : (T₁ * S₁ * T₁).trace = (S₁ * T₁ * T₁).trace := by rw [trace_mul_cycle, trace_mul_cycle]
  have c4 : (T₁ * T₁ * S₁).trace = (S₁ * T₁ * T₁).trace := by rw [trace_mul_cycle]
  have d3 : (T₂ * S₂ * T₂).trace = (S₂ * T₂ * T₂).trace := by rw [trace_mul_cycle, trace_mul_cycle]
  have d4 : (T₂ * T₂ * S₂).trace = (S₂ * T₂ * T₂).trace := by rw [trace_mul_cycle]
  rw [c1, c2, c3, c4, d3, d4, z1, z2] at tj
  have a1 := trace_A3 q₁ hq₁ (gOf s₁)
  have a2 := trace_A3 q₂ hq₂ (gOf s₂)
  rw [trace_cube_mh s₁ hs₁] at a1
  rw [trace_cube_mh s₂ hs₂] at a2
  have b1 := trace_S3 q₁ h₁ s₁ hs₁
  have b2 := trace_S3 q₂ h₂ s₂ hs₂
  change _ = _ + 3 * (S₁ * T₁ * T₁).trace at a1
  change _ = _ + 3 * (S₂ * T₂ * T₂).trace at a2
  rw [b1] at a1; rw [b2] at a2
  rw [b1, b2] at tj
  set p₁ := (S₁ * T₁ * T₁).trace; set p₂ := (S₂ * T₂ * T₂).trace
  have hp : (2 : ℂ) ^ (N₁ + N₂) ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : (2 : ℂ) ^ (N₁ + N₂) * ((3 * sigQ (qjoin q₁ q₂) (sjoin s₁ s₂) : ℤ) : ℂ) =
      (2 : ℂ) ^ (N₁ + N₂) * ((3 * sigQ q₁ s₁ * sigQ q₂ s₂
        + (tauW s₁ - sigQ q₁ s₁) * (tauW s₂ - sigQ q₂ s₂) : ℤ) : ℂ) := by
    push_cast
    rw [pow_add] at tj ⊢
    linear_combination (-3 : ℂ) * tj - (3 * p₂) * a1 - ((2 : ℂ) ^ N₁ * (tauW s₁ - sigQ q₁ s₁)) * a2
  exact_mod_cast mul_left_cancel₀ hp key

end Join

end PauliCtx.Spectral
