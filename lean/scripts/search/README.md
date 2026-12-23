# Search scripts (computed results, not Lean)

These are the simulated-annealing, tabu and product searches behind the upper-bound witnesses of v2.0 (see
`../../docs/results_log.md`, "Upper-bound searches"). They were run in a scratch directory (`/tmp/blk`, `/tmp/sa`),
so paths inside the scripts point there. Copy the folder to such a directory, or edit the paths, before running.
Compile the C programs with `gcc -O3 -o sa sa.c` (and the same for the others).
