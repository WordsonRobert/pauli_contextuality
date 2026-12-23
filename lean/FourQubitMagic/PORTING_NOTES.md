# FourQubitMagic (Zhaoting Ye, MIT) — backport to Lean/Mathlib v4.31.0

Source: github.com/LingyeNBird/four-qubit-contextuality-magic (Zenodo 10.5281/zenodo.25185609), licence in
LICENSE_Ye_MIT. All mathematics and proofs are Ye's. Edits made here (proof-preserving only):
- `Mathlib.Basic.Complex.Basic` → `Mathlib.Analysis.Complex.Basic`; `import Mathlib.Tactic` → `public import Mathlib.Tactic`.
- `= true := by rfl` on Boolean certificates → `= true := by decide +kernel` (still kernel-only, no native_decide).
- `maxRecDepth 20000` → `200000` in FourQubitCDCerts1–6.
- GeneralLowerBound.lean: two `positivity` calls written out (they timed out on 4.31).
- FourQubitW52DPLLSoundness.lean: lemmas `nat_beq_eq_beq'` and `nat_ble_eq_decide'` (Nat.beq x y = (x == y),
  Nat.ble x y = decide (x ≤ y)), true in both versions but definitional only in 4.36; used where Ye wrote `rfl`/`change`.
- TwoQubitExactMin.lean: three `rw` → `erw`; one unsolved goal remains, so this module (Ye's two-qubit result, not
  used by the PauliContextuality bridge) does not build yet. All other 31 modules build.

Update 2026-12-20 (final consolidation): TwoQubitExactMin.lean still has one unsolved goal on Lean 4.31 (a `ring`
step at line ~1072 inside Ye's two-qubit minimisation proof). It is not used by anything else, so it is removed from
the build and kept, unchanged, in `unported/TwoQubitExactMin.lean`. Every module that is built builds without error.
