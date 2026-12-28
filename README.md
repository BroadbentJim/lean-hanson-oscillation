# Oscillation stability of unary formulas in stable Banach structures

This Lean 4 project answers [Hanson’s Question 4.3](https://arxiv.org/abs/2004.03062). For a unary ball formula with parameters in a stable real or complex Banach structure, every closed infinite-dimensional subspace contains a further closed infinite-dimensional subspace on whose entire unit sphere the formula has oscillation less than any prescribed positive tolerance.

| Result | Declaration |
| --- | --- |
| Main theorem with the supremum written out | [Hanson.theorem11_sSup](Main.lean) |
| Local no-order-property version | [Hanson.theorem11_local](Main.lean) |
| Block selection on ℓₚ | [Hanson.theorem12_sSup](Hanson.lean) |
| Krivine–Maurey isomorphic containment | [Hanson.krivineMaurey](Main/Criterion.lean) |

The continuous language is implemented in this package. Include scaled distance predicates on auxiliary sorts when representing conventional metric structures. For fixed signature moduli, the local result only needs the exclusion of the order pattern in the given model. [Supplementary checks](audit/CrossCheck.lean) include the restricted model class implication, existence of the iterated limits and closedness of the embedding range.

The project was developed with OpenAI Codex. Kernel checking covers the Lean statements. The [statement audit](STATEMENT-AUDIT.md) explains how they correspond to the paper.

## Entry points

Import `Main`. The public result is `Hanson.theorem11_proved` in [Main.lean](Main.lean). Its expanded version `Hanson.theorem11_sSup` exhibits a closed infinite-dimensional subspace Z inside each prescribed closed infinite-dimensional Y, with strict oscillation bound on the entire unit sphere of Z. Parameters may range over other sorts of the structure. The same file gives model-local and affine real-valued variants.

This is a standalone Lake package. It includes the unchanged Lean sources of Theorem 1.2 in [Hanson](Hanson) and [Hanson.lean](Hanson.lean). Both real and complex specializations are exercised in [Audit.lean](Audit.lean).

## Reading order

1. [Radial](Main/Radial.lean) and [Transfer](Main/Transfer.lean) reduce the conclusion to finding an isomorphic copy of some ℓₚ in each Y and proving two analytic stability facts.
2. [Order](Main/Order.lean) proves the array argument. [Bridge](Main/Bridge.lean) applies it to the norm and to a formula after radial retraction.
3. [Logic](Main/Logic.lean), [Semantics](Main/Semantics.lean), [Language](Main/Language.lean) and [Canonical](Main/Canonical.lean) implement continuous syntax and semantics and the Banach language.
4. [Series](Main/Series.lean), [Embedding](Main/Embedding.lean) and [Subspace](Main/Subspace.lean) turn a type satisfying the power law into an actual embedding and handle nonseparable spaces.
5. [Types](Main/Types.lean) through [Select](Main/Select.lean) construct that type and select vectors. [Criterion](Main/Criterion.lean) exports `Hanson.krivineMaurey` with the usual iterated real ultralimits as hypothesis. This proves the isomorphic containment result used in Lemma 6.1. No claim of arbitrarily small distortion is needed or made.

See [proof and differences from the manuscript](PROOF.md), [statement audit](STATEMENT-AUDIT.md) and [verification report](VERIFICATION.md).

## Reproduce

Use Linux or WSL with elan, git, Bash and the pinned toolchain. From a fresh source tree with network access for dependencies run

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
lake exe cache get
lake build
lake env lean Audit.lean
lake env bash scripts/replay.sh
bash scripts/audit-log.sh verified-run.txt
bash audit/run-crosscheck.sh .
```

The log audit checks the current source and the archived log. The final command replays the supplementary checks. Alternatively, `bash scripts/verify.sh` runs the build and checks a newly produced portable.log. To produce a new log with exit markers on a machine with the local Enflo cache layout, run

```bash
CLEAN=1 REPLAY=1 bash scripts/check-cache.sh
bash scripts/audit-log.sh build.log
```

The wrapper expects Lean in `$ENFLO_BUILD/lean-4.36.0-linux` and cached packages in `$ENFLO_BUILD/project36/.lake/packages`. The default base is `$HOME/enflo-roundness-build`. The wrapper creates a new build directory with CLEAN=1.

Lean 4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are pinned. Use the supplied lake-manifest.json. Build this package on its own.
