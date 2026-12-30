> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/README.md).

# A primitive rotation for complete rec0 returns

**Lean 4.19.0 checked, off the main build.** No witness and no P196 verdict.

Write P(q,C) for the actual phase-zero template from P8UniversalPump.
For a complete T240 return P(240,C) to P(243,C), take all thirty
phase-zero cuts. Remove whole paired tiles from the residual centre at
each cut and select one of largest remaining length. The rotation is
proved on actual raw lists by commuting exact eight-step dynamics with
paired tiles. It requires neither an injective numerical valuation nor
a shorter period.

For the resulting primitive centre D, all thirty cuts satisfy a simultaneous
condition. After 8j additions from P(8j,D), the output is P(k,E), where E
is primitive, |E| ≤ |D| and 10k ≥ 81j. In particular after eight additions
from P(8,D) the output is P(9,F) with |F| + 36 = |D|. Further whole tiles
may remain inside F. The same D retains the complete q240 return.

The statement is existential over rotations. It does not give a length
lower bound for every originally presented centre C. The applicability
extends to every positive period 8N at reserve q ≥ 8N through
`Rec0Rotation.complete_return_rotation`. The concrete search equivalence
is `Rec0Rotation.t240_peak_iff`. This is a necessary early test plus the
unchanged complete return, not an assertion that an early test suffices.

## Reproduction

The pinned import tree is `24312e308a8bac32b6d3105f1531c98e688690c3`.
The canonical dependency sources were unchanged. Missing local import
objects were built with Lake. Only the two new modules underwent a new
official replay. Use the official lean4checker v4.19.0 at
`e11f65c651edd58d68ba260015d2bfde5102cd7f` on PATH.

```sh
(cd lean && lake build P196.P8ReturnReachability.Admissibility)
cd research/checkpoints/rec0-rotation
for f in *.lean.in ; do cp "$f" "${f%.in}" ; done
export LEAN_PATH=.:../../../lean/.lake/build/lib/lean
lean -DwarningAsError=true -o Rotation.olean Rotation.lean
lean -DwarningAsError=true -o Peak.olean Peak.lean
lean4checker Rotation Peak
lean -DwarningAsError=true Audit1.lean
```

The successful compiler invocations had empty stdout and stderr. Verify1.log
binds exact source and object SHA-256 hashes, checker exit, imported types
and all 19 public theorem axiom sets. The concrete endpoint uses propext,
Classical.choice and Quot.sound. The first rejected draft and original
compiler diagnostics are retained in the evidence archive. The fixes
restore the folded membership expression and give a direct divisibility
witness. No active theorem, registry or build configuration was changed.
