# Build evidence

| file | what it is |
|---|---|
| `build_and_audit_FINAL.log` | full v2.0 build log (2026-12-20), with the output of all three axiom audits |
| `audit_summary.txt` | the v1.0 audit summary (270 theorems), kept for comparison |
| `history/` | logs of earlier partial runs (R25, R26–R35), kept for the record |

## How to read `build_and_audit_FINAL.log`

The log covers two consecutive invocations of
`lake build PauliData PauliContextuality FourQubitMagic` on a build folder deleted beforehand.

1. **Lines 1–2003: first invocation.** One module, `FourQubitMagic.FourQubitCDCerts3`, was killed by the operating
   system for running out of memory: `Lean exited with code 137`, which is SIGKILL. This is a resource limit, not a
   proof error. Every other module built, and the invocation ends with `build failed` because of that one kill.
2. **From line 2004: second invocation.** Lake replays everything already built, builds `FourQubitCDCerts3`
   (`✔ [8664/8698] Built FourQubitMagic.FourQubitCDCerts3`) and the modules that depend on it, and ends with
   `Build completed successfully (8698 jobs).`

Neither run reports `declaration uses 'sorry'`. The audits print `OK` for each audited theorem and no `FAIL`; the
deduplicated list of 571 theorems is in `../audit/`.

If you build on a machine with little memory, run the same command again if a module is killed. Lake resumes where it
stopped.
