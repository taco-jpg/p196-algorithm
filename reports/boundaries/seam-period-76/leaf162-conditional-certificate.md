# N76 Leaf162: publication of an existing checked conditional certificate

Label: LEAN-VERIFIED.

The endpoint is `N76IntervalCertificate.split_leaf_162` in
`lean/P196/Boundaries/Seam76/Leaf162Checked/Split/Split162.lean`. It proves a fixed conditional
contradiction for `x : Nat → Int`. This publication makes the existing private
source available as a dependency. Repeated verification is not claimed as new
mathematics.

## Exact statement 和 scope

The endpoint retains all original premises:

| Premise class | Count | Meaning |
|---|---:|---|
| `d` premises | 79 | Membership in the listed finite integer domains. |
| `r` premises | 38 | The listed signed integer rows satisfy their exact `Covered` predicates. |
| `a` premises | 3 | `x 503 = 5`, `x 4768 = 1`, 和 `x 4769 = 1`. |

The conclusion is `False`. For an integer `z` 和 a list of integer intervals `rs`,
`Covered z rs` means that some interval `(lo, hi)` in `rs` satisfies
`lo ≤ z ∧ z ≤ hi`. The complete domains, coefficients, intervals, 和 premise order
are in the theorem declaration; none is inferred from a physical assembly.

The wrapper uses eight existing subleaf proofs. It splits first on `x 485 ∈ [1, 10]`,
then on the applicable binary-domain variables `x 4548`, `x 4218`, `x 3887`,
`x 4714`, 和 `x 4547`. The imported leaves close precisely those branches. The
three equalities in the table remain assumptions throughout.

This package does not prove that a genuine N76 moving-wall assembly supplies the
79 domains or 38 projected rows. It contains no variable-index physical map or
parent partition covering other values of the three fixed branch variables.
It therefore establishes no global N76 exclusion, accepted moving-wall edge or
cycle, decimal Lychrel witness, all-time orbit result, or conjecture decision.
No new solver algorithm, proof generator, or additional leaf is introduced.

The existing `N76AssemblyMod11` package has different premises 和 conclusions:
it derives necessary modulo-11 seam conditions from accepted moving-wall edges.
It does not supply this Leaf162 contradiction or discharge these premises.
An exact-name, namespace, branch-premise, 和 related-result audit through main
commit `86174b8a10d2beb5638a9b17197c1d7ba04be196` found no public equivalent.
The physical-model bridge remains a separate package. Its later public
[N76PhysicalBridge report](leaf162-physical-bridge.md) 和
[registry](../../../lean/registry.d/N76PhysicalBridge.json) now discharge all 79 domains
和 38 rows from the original accepted width 18 N76 edges for this exact branch.
`N76PhysicalBridge.physical_suffix_restriction` proves
`Q27[17]=5 → Q30[16]≤8 ∨ Q30[17]≤8`; it supplies no global N76 exclusion.
The earlier public-equivalence audit above retains its original commit baseline.

## Source provenance 和 preservation

The immediate source is the recovered private archive
`P196_N76_ReplayReady_Private_2026-12-22.zip`, with SHA-256:

```text
5b5949cfc33231f6c28f13fe3af38f2786207305a70aa4207292f505e844a163
```

All 14 manifest-listed payload sizes 和 hashes were verified before 和 after
replay. The original archive tree remained unchanged. Its README attributes the
ten Lean sources to `P196_N76_IntervalCertificates_Private_2026-12-22.zip` 和
`P196_N76_LastLeaf_Private_2026-12-22.zip`. The supplied
`P196_N76_SplitCertificates_Private_2026-12-22.zip` records related lineage;
this publication was copied from ReplayReady, not reconstructed from that
separate archive. The complete proof source is published in this package, so
checking the theorem requires no access to those private archives.

Exactly one elaboration repair was necessary in `restrict_sound`:

```diff
-  by_contra hn
+  apply Classical.byContradiction
+  intro hn
```

The original `import Std` did not provide `by_contra`. The replacement uses the
same contradiction argument 和 changes no theorem declaration, hypothesis,
conclusion, interval literal, or leaf proof. All 13 mathematical declaration
texts were compared with the originals 和 remain identical.

Before module relocation, the repaired primitive source has SHA-256
`f2fcc0817fc356d77f2195f1caf964f6d5962efa7d4b14106df7518c155f8bf8`.
All eight leaf sources 和 the wrapper retained their original hashes at that stage.
Public packaging changes only the import prefix `P196Private` to
`P196.N76Leaf162Checked` 和 replaces the stale private/uncompiled header with a
provenance comment. The namespace remains `N76IntervalCertificate`; all definitions,
theorem statements, certificate literals, 和 verified Lean proof bodies are preserved.

## Private replay validation

The repaired ten-module source set compiled under Lean 4.19.0 release commit
`6caaee842e94` 和 passed independent replay with the official Lean 4.19.0
`lean4checker` source commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`.
All 13 declared theorems passed `#print axioms` inspection with dependencies
contained in `{propext, Classical.choice, Quot.sound}`. No custom axiom,
`sorry`, `admit`, `native_decide`, or kernel-bypass mechanism was added.

Each compiler invocation used one Lean thread 和 one CPU, with an 8 GiB
address-space limit 和 a 1200-second limit for compilation plus kernel replay
of each module. Python execution statistics replaced the unavailable
`/usr/bin/time`; compiler, checker, layout, axiom-audit, 和 failure-stop controls
were retained. The largest recorded cumulative child RSS was 800912 KiB.
The longest module's compilation plus replay took 156.732 seconds.

These are the completed private per-file replay measurements. They do not stand
in for the separate official repository gate on the relocated public modules.

## Public registration 和 gate

The package registers ten modules 和 all 13 existing theorem endpoints.
Its root is `P196.Boundaries.Seam76.Leaf162Checked.Split.Split162`. The official gate checks the
public import paths, registry, compilation, kernel replay, 和 axiom dependencies:

```sh
python3 tools/verify.py --changed
```

The unmodified official gate passed against
`86174b8a10d2beb5638a9b17197c1d7ba04be196`: ten public modules compiled,
all ten were independently replayed, 和 all 13 registered endpoints passed the
permitted-axiom audit. It ended with `ALL CHECKS PASSED` 和 exit status 0.
The complete gate took 1040.256 seconds on one CPU with an 8 GiB address-space
limit; maximum recorded child RSS was 837308 KiB. Thus the entire build/replay
batch fitted inside the per-module twenty-minute budget. An independent
semantic review also checked the unchanged statements, eight-branch coverage,
registration, 和 exact conditional scope.

Raw replay logs, failure transcripts, 和 private evidence files remain outside
the repository. The public files contain the fixed proofs, registry, short result
note, 和 this report. Hosted verification runs separately on the published commit.
