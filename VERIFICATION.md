# Verification record for Theorem 1.1

## Environment and provenance

Ubuntu under WSL, Lean 4.36.0, x86_64-unknown-linux-gnu, release commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The mathlib commit was fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The HEADs of all nine cached packages matched lake-manifest.json.

From the Windows project directory the clean command was

```powershell
wsl.exe -d Ubuntu --exec env CLEAN=1 REPLAY=1 bash scripts/check-cache.sh
```

The wrapper created a fresh build directory with mktemp. It reused cached external dependencies and started with no local build products. I used cmp to compare all 42 Lean files, lakefile.toml, lean-toolchain, lake-manifest.json and scripts/replay.sh with the build copy. All matched. Hanson.lean and all 13 Hanson submodules also matched the separate Theorem 1.2 project. The new package contains 41 library files and one separate audit file.

## Elaboration and source review

* `lake build` exited 0 with 5,079 jobs. Warnings recommend the module system for imports in Hanson.Statement and Main.Radial. Two linter warnings concern automatically included unused section variables in KM.copies_add and KM.build. There were no incomplete-proof warnings.
* `lake env lean Audit.lean` exited 0. It printed the syntax, semantics, stability, Banach presentation, subspace and oscillation definitions and the public theorem types. It also elaborated applications for ℝ and ℂ with arbitrary parameter contexts.
* A separate PowerShell scan across all Lean files for placeholders, custom axioms, unsafe or opaque declarations, code generation, metaprogramming and option overrides matched only the words “partial sums” in a comment in Hanson/Uniform.lean. The shell audit additionally checks the transcript. A textual scan is supplementary to dependency analysis and replay.
* `sha256sum -c SHA256SUMS` exited 0 for the original development package. The publication manifest covers the distributed scripts and supplementary checks and uses LF line endings. All shell scripts passed bash -n. The portable network installation script is supplied for reproduction. This run used the local cache wrapper.

## Dependency results

Each of the following 32 declarations in namespace Hanson printed exactly `[propext, Classical.choice, Quot.sound]`. The transcript contains each complete line.

| Part | Declarations |
| --- | --- |
| Analytic theorem and transfer | theorem12_proved, theorem12_sSup, transfer |
| Continuous logic | StableMatrix.commutes, Logic.Formula.uc, Logic.stable_commutes, Logic.norm_stable, Logic.radial_dl, Logic.baseBanach |
| Type product and cone | KM.norm_matrix, KM.left, KM.round_cone |
| Approximation and diagonal | KM.taper, KM.taper_mix, KM.approximate, KM.eigen |
| Exponent and exclusion of max | KM.exponent, KM.Ray.power, KM.noIdem, KM.power_exists |
| Extraction | KM.select, KM.estimates, KM.embedding, KM.separableKM |
| Subspace theorem | km_iff, krivineMaurey, hereditary, proposition62 |
| Main result | theorem11_local, theorem11_proved, theorem11_sSup, theorem11_affine |

## Kernel replay

The script runs with one Lean thread. It invokes `leanchecker -v` separately on each module under Hanson and Main. All 39 checks exited 0. Each checks the declarations against the imported environment. The separate processes avoid the prefix-wide mode that previously crashed during development of Theorem 1.2.

For the exact root, `leanchecker --fresh -v Main` replays the transitive environment, including both library roots, into an empty environment. Audit.lean is a separate elaboration test. The pinned LeanChecker.lean and Lean/Replay.lean implement this mode. Replay skips unsafe and partial constants and checks generated constructors and recursors against their inductives. This is another execution of Lean's own kernel. It supplies no independent implementation of that kernel.

**Final result.** The fresh Main replay, isolated replay script and complete clean wrapper all exited 0. The archived [verified-run.txt](verified-run.txt) is a copy of the original build.log with the local build path removed. I ran `bash scripts/audit-log.sh verified-run.txt` and `sha256sum -c SHA256SUMS` under WSL with errexit. Both exited 0. The former checked the Lean source, the 32 exact axiom reports, both elaboration markers, all 39 individual replay markers and the fresh root and replay completion markers.
