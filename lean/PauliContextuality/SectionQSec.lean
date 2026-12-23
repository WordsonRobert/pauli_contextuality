import PauliContextuality.SectionTransfer
import PauliContextuality.SectionQFamily

/-
# Hyperbolic quadrics through their symplectic sections

For a nonsingular point `x` of the hyperbolic quadric form (`q⁺(x) = 1`), the section `x^⊥ ∩ Q⁺(N+1)` is a copy of
the symplectic space `W(N)` with its lines and signs. For `x = Y` on the last qubit the copy is the lift
`a ↦ a ⊗ Y^{q⁺(a)}` (`liftY`); every other nonsingular point is reached by reflections `v ↦ v + ω(v,w) w` with
`q⁺(w) = 1`, which preserve `q⁺` (`isOrth_refl`, `orth_trans`). Averaging an optimal assignment over all sections
(`uniform_cover`) gives

  `#{nonsingular points} · deg W(N) ≤ c · deg Q⁺(N+1)`   (`QPs_sec_bound`),

where `c` is the number of sections through a line. Instances:
* `QPs4_ge_sec`, `QPs4_eq`: deg Q⁺(7,2) = 315 (lower bound from deg W(5,2) ≥ 63, upper bound from `QPs_fam4 0`).
* `QPs5_sec`: 496 · deg W(7,2) ≤ 112 · deg Q⁺(9,2); `QPs5_ge_sec`: deg Q⁺(9,2) ≥ 6444;
  `QPs5_ge_of_W7`: deg W(7,2) ≥ 1575 implies deg Q⁺(9,2) ≥ 6975 (= the known upper bound).
* `QPs6_sec`: 2016 · deg W(9,2) ≤ 480 · deg Q⁺(11,2); `QPs6_ge_sec`: deg Q⁺(11,2) ≥ 120923.
The line coverage on 5 and 6 qubits is reduced to a point count by `card_joint` / `cov_of_pt`.
-/

namespace PauliCtx.SectionSquare

open Spectral Config

variable {N : ℕ}

/-- `a ↦ a ⊗ Y^{q⁺(a)}`: the lift of an `N`-qubit label into the hyperbolic quadric on `N+1` qubits. -/
def liftY (a : V N) : V (N + 1) :=
  (Fin.snoc (α := fun _ => F) a.1 (qplus a), Fin.snoc (α := fun _ => F) a.2 (qplus a))

theorem liftY_inj : Function.Injective (liftY (N := N)) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := congrFun h1 (Fin.castSucc i); simpa [liftY] using this
  · have := congrFun h2 (Fin.castSucc i); simpa [liftY] using this

theorem omega_liftY (a b : V N) : omega (liftY a) (liftY b) = omega a b := by
  unfold omega; rw [Fin.sum_univ_castSucc]; simp [liftY]
  generalize qplus a * qplus b = t; revert t; decide

theorem qplus_liftY (a : V N) : qplus (liftY a) = 0 := by
  have h : qplus (liftY a) = qplus a + qplus a * qplus a := by
    show (∑ i, (liftY a).1 i * (liftY a).2 i) = _
    rw [Fin.sum_univ_castSucc]; simp only [liftY, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  rw [h]; generalize qplus a = t; revert t; decide

theorem liftY_add {a b : V N} (h : omega a b = 0) : liftY (a + b) = liftY a + liftY b := by
  have hq : qplus (a + b) = qplus a + qplus b := by rw [qplus_add, h, add_zero]
  unfold liftY
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hq]

theorem liftY_zero : liftY (0 : V N) = 0 := by
  have h := liftY_add (omega_self (0 : V N))
  rw [add_zero] at h
  have : liftY (0 : V N) + liftY 0 = 0 := add_self_V _
  rw [← h] at this; exact this

def liftYE : V N ↪ V (N + 1) := ⟨liftY, liftY_inj⟩

theorem liftY_isLine {a b : V N} (h : IsLine a b (a + b)) :
    IsLine (liftY a) (liftY b) (liftY a + liftY b) := by
  have hc : liftY a + liftY b = liftY (a + b) := (liftY_add h.comm).symm
  have nz : ∀ x : V N, x ≠ 0 → liftY x ≠ 0 := fun x hx h' =>
    hx (liftY_inj (h'.trans liftY_zero.symm))
  refine ⟨liftY_inj.ne h.ne_ab, ?_, ?_, nz _ h.nz_a, nz _ h.nz_b, ?_, add_self_V _, ?_⟩
  · rw [hc]; exact liftY_inj.ne h.ne_ac
  · rw [hc]; exact liftY_inj.ne h.ne_bc
  · rw [hc]; exact nz _ h.nz_c
  · rw [omega_liftY]; exact h.comm

theorem tri_liftY {a b : V N} (h : omega a b = 0) :
    (tri (a, b)).map liftYE = tri (liftY a, liftY b) := by
  simp [tri, Finset.map_insert, liftYE, liftY_add h]

theorem liftL_sub {L : Finset (Finset (V N))} (hL : L ⊆ (W N).lines) :
    L.image (fun l => l.map liftYE) ⊆ (W (N + 1)).lines := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨a, b, h, rfl⟩ := mem_W_lines.1 (hL hm)
  rw [tri_liftY h.comm]; exact tri_mem_W (liftY_isLine h)

/-- Lifting preserves degree (the sign structure is carried by commutation alone, ALG-3). -/
theorem deg_liftY (L : Finset (Finset (V N))) (hL : L ⊆ (W N).lines) :
    ((W (N + 1)).sub _ (liftL_sub hL)).deg = ((W N).sub L hL).deg := by
  set S := (W (N + 1)).sub _ (liftL_sub hL)
  have hmem : ∀ l ∈ L, l.map liftYE ∈ S.lines := fun l hl => Finset.mem_image_of_mem _ hl
  rw [← deg_comap S liftYE L hmem rfl]
  symm
  refine deg_invariant ((W N).sub L hL) (S.comap liftYE L hmem) id liftY (real_sub L hL) ?_ rfl
    (fun p q => omega_liftY p q)
  refine ⟨liftY_inj, fun l hl => ?_⟩
  obtain ⟨a, b, h, rfl⟩ := mem_W_lines.1 (hL hl)
  refine ⟨a, b, a + b, rfl, by rw [liftY_add h.comm]; exact liftY_isLine h, ?_⟩
  show (W (N + 1)).sign ((tri (a, b)).map liftYE) = _
  rw [tri_liftY h.comm, W_sign_tri (liftY_isLine h), liftY_add h.comm]

/-! ### sections of the hyperbolic quadric at non-singular points -/

/-- `Y` on the last qubit -/
def y0 : V (N + 1) := (Fin.snoc (α := fun _ => F) 0 1, Fin.snoc (α := fun _ => F) 0 1)

theorem qplus_y0 : qplus (y0 (N := N)) = 1 := by
  unfold qplus; rw [Fin.sum_univ_castSucc]; simp [y0]

theorem omega_liftY_y0 (a : V N) : omega (liftY a) y0 = 0 := by
  unfold omega; rw [Fin.sum_univ_castSucc]; simp [liftY, y0]
  generalize qplus a = t; revert t; decide

theorem QPs_sub_W (n : ℕ) : QPs n ⊆ Wpts n := by
  intro p hp; rw [mem_Wpts]; rintro rfl; exact zero_notin_QPs n hp

/-- lines of Q⁺ on `n` qubits, as lines of `W n` -/
noncomputable def LQ (n : ℕ) : Finset (Finset (V n)) := (configX (QPs n) (zero_notin_QPs n)).lines

theorem LQ_sub (n : ℕ) : LQ n ⊆ (W n).lines :=
  configX_lines_mono (zero_notin_QPs n) (zero_not_mem_W n) (QPs_sub_W n)

theorem deg_LQ (n : ℕ) : ((W n).sub (LQ n) (LQ_sub n)).deg = (configX (QPs n) (zero_notin_QPs n)).deg :=
  deg_sub_configX (zero_notin_QPs n) (zero_not_mem_W n) (QPs_sub_W n)

/-- the section of Q⁺ at `x`: lines of Q⁺ inside `x^⊥` -/
noncomputable def secL (n : ℕ) (x : V n) : Finset (Finset (V n)) :=
  (LQ n).filter (fun l => ∀ p ∈ l, omega p x = 0)

theorem secL_sub_LQ (n : ℕ) (x : V n) : secL n x ⊆ LQ n := Finset.filter_subset _ _

theorem secL_sub (n : ℕ) (x : V n) : secL n x ⊆ (W n).lines := (secL_sub_LQ n x).trans (LQ_sub n)

theorem deg_sub_mono {α : Type} [Fintype α] [DecidableEq α] (C : Config α)
    {L₁ L₂ : Finset (Finset α)} (h₁₂ : L₁ ⊆ L₂) (h₂ : L₂ ⊆ C.lines) :
    (C.sub L₁ (h₁₂.trans h₂)).deg ≤ (C.sub L₂ h₂).deg := by
  obtain ⟨s, hs⟩ := (C.sub L₂ h₂).exists_opt
  rw [← hs]
  refine (deg_le _ s).trans ?_
  rw [violated_sub, violated_sub]
  exact Finset.card_le_card (Finset.inter_subset_inter_left h₁₂)

theorem mem_LQ {n : ℕ} {l : Finset (V n)} :
    l ∈ LQ n ↔ ∃ p ∈ OP (QPs n), tri p = l := by
  unfold LQ configX; simp

theorem lift_sub_sec : (W N).lines.image (fun l => l.map liftYE) ⊆ secL (N + 1) y0 := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨a, b, h, rfl⟩ := mem_W_lines.1 hm
  rw [tri_liftY h.comm]
  have hQ : ∀ c : V N, c ≠ 0 → liftY c ∈ QPs (N + 1) := fun c hc => by
    simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => hc (liftY_inj (h'.trans liftY_zero.symm)), qplus_liftY c⟩
  refine Finset.mem_filter.2 ⟨mem_LQ.2 ⟨(liftY a, liftY b), mem_OP.2 ⟨hQ a h.nz_a, hQ b h.nz_b,
    by rw [omega_liftY]; exact h.comm, by rw [← liftY_add h.comm]; exact hQ _ h.nz_c⟩, rfl⟩, ?_⟩
  intro p hp
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact omega_liftY_y0 a
  · exact omega_liftY_y0 b
  · rw [← liftY_add h.comm]; exact omega_liftY_y0 _

theorem deg_sec_y0 : (W N).deg ≤ ((W (N + 1)).sub (secL (N + 1) y0) (secL_sub _ _)).deg := by
  have h1 := deg_liftY (W N).lines (subset_refl _)
  rw [Config.sub_self] at h1
  rw [← h1]
  exact deg_sub_mono _ lift_sub_sec (secL_sub _ _)

/-! ### orthogonal maps -/

def IsOrth {n : ℕ} (g : Equiv.Perm (V n)) : Prop := g ∈ Sp n ∧ ∀ p, qplus (g p) = qplus p

theorem IsOrth.mul {n : ℕ} {g h : Equiv.Perm (V n)} (hg : IsOrth g) (hh : IsOrth h) : IsOrth (g * h) :=
  ⟨(Sp n).mul_mem hg.1 hh.1, fun p => by simp only [Equiv.Perm.mul_apply]; rw [hg.2, hh.2]⟩

theorem isOrth_one {n : ℕ} : IsOrth (1 : Equiv.Perm (V n)) := ⟨(Sp n).one_mem, fun _ => rfl⟩

theorem isOrth_refl {n : ℕ} {w : V n} (hw : qplus w = 1) : IsOrth (transvP w) := by
  refine ⟨transvP_symp w, fun p => ?_⟩
  rw [transvP_apply]
  rcases F_cases (omega p w) with h | h
  · rw [h, zero_smul, add_zero]
  · rw [h, one_smul, qplus_add, hw, h]; generalize qplus p = t; revert t; decide

theorem refl_moves {n : ℕ} {a b : V n} (h : omega a b = 1) : transvP (a + b) a = b := by
  rw [transvP_apply, omega_add_right, omega_self, zero_add, h, one_smul, ← add_assoc, add_self_V,
    zero_add]

theorem qplus_add_one {n : ℕ} {a b : V n} (ha : qplus a = 1) (hb : qplus b = 1) (h : omega a b = 1) :
    qplus (a + b) = 1 := by rw [qplus_add, ha, hb, h]; decide

theorem orth_trans {n : ℕ} (x₀ x : V n) (h₀ : qplus x₀ = 1) (hx : qplus x = 1)
    (htr : x = x₀ ∨ omega x₀ x = 1 ∨ ∃ y, qplus y = 1 ∧ omega x₀ y = 1 ∧ omega y x = 1) :
    ∃ g, IsOrth g ∧ g x₀ = x := by
  rcases htr with rfl | h | ⟨y, hy, h1, h2⟩
  · exact ⟨1, isOrth_one, rfl⟩
  · exact ⟨_, isOrth_refl (qplus_add_one h₀ hx h), refl_moves h⟩
  · refine ⟨transvP (y + x) * transvP (x₀ + y), (isOrth_refl (qplus_add_one hy hx h2)).mul
      (isOrth_refl (qplus_add_one h₀ hy h1)), ?_⟩
    rw [Equiv.Perm.mul_apply, refl_moves h1, refl_moves h2]

theorem imgL_secL {n : ℕ} {g : Equiv.Perm (V n)} (hg : IsOrth g) (x : V n) :
    imgL g (secL n x) ⊆ secL n (g x) := by
  have hs : IsSymp g := hg.1
  intro l hl
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨hmQ, hmx⟩ := Finset.mem_filter.1 hm
  obtain ⟨p, hp, rfl⟩ := mem_LQ.1 hmQ
  obtain ⟨h1, h2, h3, h4⟩ := mem_OP.1 hp
  have hQ : ∀ c, c ∈ QPs n → g c ∈ QPs n := fun c hc => by
    simp only [QPs, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨fun h' => hc.1 (g.injective (h'.trans hs.map_zero.symm)), by rw [hg.2]; exact hc.2⟩
  have htri : (tri p).map g.toEmbedding = tri (g p.1, g p.2) := by
    simp [tri, Finset.map_insert, hs.1]
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · rw [htri]
    exact mem_LQ.2 ⟨(g p.1, g p.2), mem_OP.2 ⟨hQ _ h1, hQ _ h2, by rw [hs.2]; exact h3,
      by rw [← hs.1]; exact hQ _ h4⟩, rfl⟩
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hq
    show omega (g q') (g x) = 0
    rw [hs.2]; exact hmx q' hq'

theorem deg_sec_ge {x : V (N + 1)} (hx : qplus x = 1)
    (htr : x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1) :
    (W N).deg ≤ ((W (N + 1)).sub (secL (N + 1) x) (secL_sub _ _)).deg := by
  obtain ⟨g, hg, rfl⟩ := orth_trans y0 x qplus_y0 hx htr
  refine (deg_sec_y0 (N := N)).trans ?_
  rw [← deg_imgL hg.1 (secL (N + 1) y0) (secL_sub _ _)]
  exact deg_sub_mono _ (imgL_secL hg y0) (secL_sub _ _)

/-- **Section bound for the hyperbolic quadric.** If every line of Q⁺ on `N+1` qubits lies in
exactly `c` sections `x^⊥` (`q⁺(x) = 1`) and every non-singular point is reached from `y0` by at
most two reflections, then `#{q⁺ = 1} · deg W(N) ≤ c · deg Q⁺(N+1)`. -/
theorem QPs_sec_bound (c : ℕ) (hc : 0 < c)
    (hcov : ∀ l ∈ LQ (N + 1),
      (Finset.univ.filter (fun x : {x : V (N + 1) // qplus x = 1} => l ∈ secL (N + 1) x.1)).card = c)
    (htr : ∀ x : V (N + 1), qplus x = 1 →
      x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1) :
    Fintype.card {x : V (N + 1) // qplus x = 1} * (W N).deg ≤
      c * (configX (QPs (N + 1)) (zero_notin_QPs _)).deg := by
  have hdeg : ∀ (x : {x : V (N + 1) // qplus x = 1}) (t : V (N + 1) → F),
      (W N).deg ≤ (((W (N + 1)).sub (LQ (N + 1)) (LQ_sub _)).violated t ∩ secL (N + 1) x.1).card := by
    intro x t
    have e : ((W (N + 1)).sub (LQ (N + 1)) (LQ_sub _)).violated t ∩ secL (N + 1) x.1 =
        ((W (N + 1)).sub _ (secL_sub _ x.1)).violated t := by
      rw [violated_sub, violated_sub, Finset.inter_assoc,
        Finset.inter_eq_right.2 (secL_sub_LQ _ x.1)]
    rw [e]
    exact (deg_sec_ge x.2 (htr x.1 x.2)).trans (deg_le _ t)
  obtain ⟨s, hs⟩ := ((W (N + 1)).sub (LQ (N + 1)) (LQ_sub _)).exists_opt
  have key := uniform_cover ((W (N + 1)).sub (LQ (N + 1)) (LQ_sub _))
    (fun x : {x : V (N + 1) // qplus x = 1} => secL (N + 1) x.1) (fun x => secL_sub_LQ _ _) c
    (W N).deg hc hcov hdeg s
  rw [hs, deg_LQ] at key
  exact key

theorem cov_of (n c : ℕ)
    (h : ∀ p ∈ OP (QPs n), (Finset.univ.filter
      (fun x : V n => qplus x = 1 ∧ omega p.1 x = 0 ∧ omega p.2 x = 0)).card = c) :
    ∀ l ∈ LQ n, (Finset.univ.filter (fun x : {x : V n // qplus x = 1} => l ∈ secL n x.1)).card = c := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := mem_LQ.1 hl
  rw [← h p hp]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    have hm := (Finset.mem_filter.1 hx').2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, hm _ ?_, hm _ ?_⟩ <;> simp [tri]
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro y hy
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hy
    refine ⟨⟨y, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨hl, ?_⟩⟩, rfl⟩
    intro q hq
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact h2
    · exact h3
    · rw [omega_add_left, h2, h3, add_zero]

theorem cov4 : ∀ p ∈ OP (QPs (3 + 1)), (Finset.univ.filter
    (fun x : V (3 + 1) => qplus x = 1 ∧ omega p.1 x = 0 ∧ omega p.2 x = 0)).card = 24 := by native_decide

theorem trans4 : ∀ x : V (3 + 1), qplus x = 1 →
    x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1 := by native_decide

theorem card_ns4 : Fintype.card {x : V (3 + 1) // qplus x = 1} = 120 := by
  rw [Fintype.card_subtype]; native_decide

theorem degQP_congr {a b : ℕ} (h : a = b) :
    (configX (QPs a) (zero_notin_QPs _)).deg = (configX (QPs b) (zero_notin_QPs _)).deg := by
  subst h; rfl

/-- **deg Q⁺(7,2) ≥ 315** from deg W(5,2) ≥ 63 by the section bound. -/
theorem QPs4_ge_sec : 315 ≤ (configX (QPs 4) (zero_notin_QPs _)).deg := by
  have h := QPs_sec_bound (N := 3) 24 (by norm_num) (cov_of (3 + 1) 24 cov4) trans4
  rw [card_ns4] at h
  have hw := W5_ge_sq
  rw [degQP_congr (show 3 + 1 = 4 from rfl)] at h
  generalize (configX (QPs 4) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 3).deg = w at h hw
  omega

/-- **deg Q⁺(7,2) = 315**, both directions in Lean: the section bound and the 4-qubit block family. -/
theorem QPs4_eq : (configX (QPs 4) (zero_notin_QPs _)).deg = 315 := by
  refine le_antisymm ?_ QPs4_ge_sec
  have h : 96 * ((configX (QPs (3 * 0 + 4)) (zero_notin_QPs _)).deg : ℤ) ≤ _ := QPs_fam4 0
  rw [degQP_congr (show 3 * 0 + 4 = 4 from rfl)] at h
  generalize (configX (QPs 4) (zero_notin_QPs _)).deg = d at h ⊢
  norm_num at h; omega

/-- Counting identity: for `f g` with values in `F`, the joint zero set is determined by the zero sets of
`f`, `g` and `f + g`. -/
theorem card_joint {α : Type*} (S : Finset α) (f g : α → F) :
    2 * (S.filter (fun x => f x = 0 ∧ g x = 0)).card + S.card =
      (S.filter (fun x => f x = 0)).card + (S.filter (fun x => g x = 0)).card +
        (S.filter (fun x => f x + g x = 0)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize f x = u; generalize g x = v; revert u v; decide

/-- Coverage of a line from coverage of a point: if every singular point is orthogonal to exactly `E`
nonsingular points, every line lies in exactly `c` nonsingular sections, where `2c + T = 3E`. -/
theorem cov_of_pt (n c E T : ℕ) (hT : (Finset.univ.filter (fun x : V n => qplus x = 1)).card = T)
    (hE : ∀ v ∈ QPs n, (Finset.univ.filter (fun x : V n => qplus x = 1 ∧ omega v x = 0)).card = E)
    (hc : 2 * c + T = 3 * E) :
    ∀ p ∈ OP (QPs n), (Finset.univ.filter
      (fun x : V n => qplus x = 1 ∧ omega p.1 x = 0 ∧ omega p.2 x = 0)).card = c := by
  intro p hp
  obtain ⟨h1, h2, -, h3⟩ := mem_OP.1 hp
  have key := card_joint (Finset.univ.filter (fun x : V n => qplus x = 1))
    (fun x => omega p.1 x) (fun x => omega p.2 x)
  simp only [Finset.filter_filter] at key
  have e1 := hE _ h1
  have e2 := hE _ h2
  have e3 := hE _ h3
  simp only [omega_add_left] at e3
  rw [hT, e1, e2, e3] at key
  omega

theorem ptcov5 : ∀ v ∈ QPs (4 + 1),
    (Finset.univ.filter (fun x : V (4 + 1) => qplus x = 1 ∧ omega v x = 0)).card = 240 := by native_decide

theorem card_ns5' : (Finset.univ.filter (fun x : V (4 + 1) => qplus x = 1)).card = 496 := by native_decide

theorem cov5 : ∀ p ∈ OP (QPs (4 + 1)), (Finset.univ.filter
    (fun x : V (4 + 1) => qplus x = 1 ∧ omega p.1 x = 0 ∧ omega p.2 x = 0)).card = 112 :=
  cov_of_pt _ 112 240 496 card_ns5' ptcov5 (by norm_num)

theorem trans5 : ∀ x : V (4 + 1), qplus x = 1 →
    x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1 := by native_decide

theorem card_ns5 : Fintype.card {x : V (4 + 1) // qplus x = 1} = 496 := by
  rw [Fintype.card_subtype]; exact card_ns5'

/-- The section inequality on 5 qubits: `496 · deg W(7,2) ≤ 112 · deg Q⁺(9,2)`. -/
theorem QPs5_sec : 496 * (W 4).deg ≤ 112 * (configX (QPs 5) (zero_notin_QPs _)).deg := by
  have h := QPs_sec_bound (N := 4) 112 (by norm_num) (cov_of (4 + 1) 112 cov5) trans5
  rw [card_ns5, degQP_congr (show 4 + 1 = 5 from rfl)] at h
  exact h

/-- **deg Q⁺(9,2) ≥ 6444** (unconditional; from deg W(7,2) ≥ 1455). -/
theorem QPs5_ge_sec : 6444 ≤ (configX (QPs 5) (zero_notin_QPs _)).deg := by
  have h := QPs5_sec
  have hw := W7_ge_sq
  generalize (configX (QPs 5) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 4).deg = w at h hw
  omega

/-- If deg W(7,2) ≥ 1575 (the value others report), then deg Q⁺(9,2) ≥ 6975, matching the known
upper bound 6975. -/
theorem QPs5_ge_of_W7 (hw : 1575 ≤ (W 4).deg) : 6975 ≤ (configX (QPs 5) (zero_notin_QPs _)).deg := by
  have h := QPs5_sec
  generalize (configX (QPs 5) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 4).deg = w at h hw
  omega

theorem ptcov6 : ∀ v ∈ QPs (5 + 1),
    (Finset.univ.filter (fun x : V (5 + 1) => qplus x = 1 ∧ omega v x = 0)).card = 992 := by native_decide

theorem card_ns6' : (Finset.univ.filter (fun x : V (5 + 1) => qplus x = 1)).card = 2016 := by native_decide

theorem trans6 : ∀ x : V (5 + 1), qplus x = 1 →
    x = y0 ∨ omega y0 x = 1 ∨ ∃ y, qplus y = 1 ∧ omega y0 y = 1 ∧ omega y x = 1 := by native_decide

theorem cov6 : ∀ p ∈ OP (QPs (5 + 1)), (Finset.univ.filter
    (fun x : V (5 + 1) => qplus x = 1 ∧ omega p.1 x = 0 ∧ omega p.2 x = 0)).card = 480 :=
  cov_of_pt _ 480 992 2016 card_ns6' ptcov6 (by norm_num)

theorem card_ns6 : Fintype.card {x : V (5 + 1) // qplus x = 1} = 2016 := by
  rw [Fintype.card_subtype]; exact card_ns6'

/-- The section inequality on 6 qubits: `2016 · deg W(9,2) ≤ 480 · deg Q⁺(11,2)`. -/
theorem QPs6_sec : 2016 * (W 5).deg ≤ 480 * (configX (QPs 6) (zero_notin_QPs _)).deg := by
  have h := QPs_sec_bound (N := 5) 480 (by norm_num) (cov_of (5 + 1) 480 cov6) trans6
  rw [card_ns6, degQP_congr (show 5 + 1 = 6 from rfl)] at h
  exact h

/-- **deg Q⁺(11,2) ≥ 120923**, from deg W(9,2) ≥ 28791. With `QPs6_le_fam`: 120923 ≤ deg Q⁺(11,2) ≤ 144004. -/
theorem QPs6_ge_sec : 120923 ≤ (configX (QPs 6) (zero_notin_QPs _)).deg := by
  have h := QPs6_sec
  have hw := W9_ge_sq
  generalize (configX (QPs 6) (zero_notin_QPs _)).deg = d at h ⊢
  generalize (W 5).deg = w at h hw
  omega

end PauliCtx.SectionSquare
