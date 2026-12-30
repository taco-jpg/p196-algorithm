> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result2.md).

# A fixed schedule for rec0 returns

**Checked, off-build.** Continuation of 36401f16d2889ae09fea2c8f9f79cb2cd78f3a4e.
Write P(q,C) for the complete phase-zero rec0 template. The new
Rec0Rotation.t240_chain_iff replaces a q240 to q243 raw return by the
existence of thirty linked eight-addition edges, all with input reserve 8.
Exactly edges numbered 0, 10 and 20 (zero-based) have output reserve 9.
All others have output reserve 8. The terminal list must equal the initial
list literally, the initial list is primitive and all lists are bounded by 18.
No fixed point at time 80 or 160 is imposed. The reverse implication
uses no primitive hypothesis, as shown by Rec0Rotation.chain_lychrel.

Rec0Rotation.chain_length leaves one free length L. At each j in 0..30
the length is L + 4*((j+9)%10). The sequence of lengths is thus
L+36,L,L+4,...,L+32 and repeats, with final length L+36.
Recovery after 8j steps in the core is exactly 8j + ceil(j/10) tiles
when the remainder is allowed to retain further whole tiles.
All statements are about full lists. No solution of those linked equations,
no actual decimal Lychrel example and no conclusion on the orbit of 196
is asserted.

Starting with the exact first checkpoint imports and two checked objects,
from the same directory, materialize the .lean.in files by removing the
.in suffix in a working copy. The clean strict compiler emitted no text.

```sh
export LEAN_PATH=.:../../../lean/.lake/build/lib/lean
lean -DwarningAsError=true -o Schedule.olean Schedule.lean
lean4checker Schedule
lean -DwarningAsError=true Audit2.lean
```

The archive contains the actual compiled object and first compilation
input/log. The imported audit and raw exit log in Verify2.log cover all
seven theorem types and their axiom sets. Only propext, Classical.choice
and Quot.sound occur. The first checkpoint's preparation logs retain the
initial catalog extension rejection and corrected .lean.in run. The main
changed-only verifier selected zero active modules. Proof evidence comes
from the strict individual compiles, replays and imported axiom checks.
No central catalog or branch is being activated by this checkpoint.
