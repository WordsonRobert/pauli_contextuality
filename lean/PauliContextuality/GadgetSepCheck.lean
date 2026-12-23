/-
GadgetSepCheck.lean — item 6 (R34): the gadget as bit masks and the two exhaustive checks (native_decide).
For one Peres–Mermin gadget and every set U of its 18 lines (all 2^18 of them, checked with plain bit
arithmetic and native_decide, then transferred to the Finset statements by proved bridge lemmas):
  * `gad_aux_two`      : a proper nonempty U leaves at least two auxiliary points uncancelled;
  * `gad_weight_three` : with any flips of the three target blocks, total weight ≤ 3 forces U to be a single line
                         (no flips) or the complement of one (all flips).
-/
import PauliContextuality.GadgetReal

namespace PauliCtx.Hardness

open Finset

/-! ### the gadget as bit masks -/

/-- auxiliary points of each gadget line, as 21-bit masks -/
def amask : Array ℕ := #[513, 1026, 2052, 4104, 8208, 16416, 32832, 65664, 131328, 262656, 532480, 1179648, 7, 56, 448, 299008, 590848, 1067008]
/-- target slots (i, r) ↦ bit 4i + r of each gadget line, as 12-bit masks -/
def cmask : Array ℕ := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 0, 0, 0, 0, 0, 0]

def auxIn' (j : Fin 18) (k : Fin 21) : Bool := (amask.getD j.val 0).testBit k.val
def tgtIn' (j : Fin 18) (i : Fin 3) (r : Fin 4) : Bool := (cmask.getD j.val 0).testBit (4 * i.val + r.val)

theorem auxIn'_iff : ∀ j k, auxIn' j k = true ↔ ∃ i, gvar j i = Sum.inr k := by decide
theorem tgtIn'_iff : ∀ j i r, tgtIn' j i r = true ↔ ∃ i', gvar j i' = Sum.inl (i, r) := by decide

/-! ### fast versions (core functions only) -/

def cntA (m k : ℕ) : ℕ := (List.range 18).countP (fun j => m.testBit j && (amask.getD j 0).testBit k)
def cntT (m t : ℕ) : ℕ := (List.range 18).countP (fun j => m.testBit j && (cmask.getD j 0).testBit t)
def fAuxW (m : ℕ) : ℕ := (List.range 21).countP (fun k => cntA m k % 2 == 1)
def fTgt (m fb i : ℕ) : ℕ := (List.range 4).countP (fun r => (cntT m (4 * i + r) % 2 == 1) != fb.testBit i)
def fTgtW (m fb : ℕ) : ℕ := fTgt m fb 0 + fTgt m fb 1 + fTgt m fb 2

def chk1 (m : ℕ) : Bool := m == 0 || m == 2 ^ 18 - 1 || decide (2 ≤ fAuxW m)
def chk2 (m fb : ℕ) : Bool :=
  m == 0 || m == 2 ^ 18 - 1 || decide (3 < fAuxW m + fTgtW m fb) ||
    (List.range 18).any (fun j => (m == 2 ^ j && fb == 0) || (m == (2 ^ 18 - 1) ^^^ 2 ^ j && fb == 7))

theorem chk1_all : Nat.all (2 ^ 18) (fun m _ => chk1 m) = true := by native_decide
theorem chk2_all : Nat.all (2 ^ 18) (fun m _ => Nat.all 8 (fun fb _ => chk2 m fb)) = true := by native_decide


end PauliCtx.Hardness
