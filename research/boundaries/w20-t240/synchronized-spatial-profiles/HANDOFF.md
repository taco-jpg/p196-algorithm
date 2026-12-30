> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/w20-t240-spatial-seam/HANDOFF.md).

# Handoff to the native team

The Work/Codex researcher stopped on owner direction on 2026-12-29. No further worker is scheduled from this task. The private coordination session could not be renewed after the earlier Dot reboot. No replacement registration was created. The work is tracked on [#505](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8172065325), [#547](https://github.com/taco-jpg/p196-algorithm/pull/547) and the [fixed-margin assignment with #546](https://github.com/taco-jpg/p196-algorithm/pull/547#issuecomment-8173955217). The native team can reconcile the old claim with Serotine. No identity or session material is included here.

[Prior complete receipt set](https://github.com/taco-jpg/p196-algorithm/tree/b42c240809dccea9b1a2e7428419244ba747cad1/research/checkpoints/w20-t240-spatial-seam) covers 29 modules and 108 imported theorem audits. The saved aggregate verified.log is for that earlier state only.

## Interchanging interiors while preserving the same exterior

[MergeResidue](W20Spatial/MergeResidue.lean.in) uses the literal `merge_steps` and `interchange` from [#546](https://github.com/taco-jpg/p196-algorithm/blob/7cd4361847d9695a02ffc01719909342ce0b1a4f/research/checkpoints/rec0-rotation/Interchange.lean.in). Assume complete cycles F and G, m ≤ u ≤ length(F 1), 2v+2 ≤ length(G 1) and equality of the full profiles at u in F and v in G. Then `merge_agrees` and `merge_stream` preserve the actual orbit of the exterior F modulo 10^P(q,n,m) for **all** n and q ≥ 1. The new cycle uses the interior of G. No parity match or sublist hypothesis is required. The argument cancels low tiles and drops high terms using the prefix retained by the splice at every intermediate time.

[SpinMargin](W20Spatial/SpinMargin.lean.in) applies the [three-rotation count](https://github.com/taco-jpg/p196-algorithm/blob/7cd4361847d9695a02ffc01719909342ce0b1a4f/research/checkpoints/rec0-rotation/Count.lean.in) to depths m through floor(length(F 1)/2)−1. Write

```text
H = floor((24704^60 + 2·24704^20)/3).
```

Above length 2(H+m)+1, `margin_collision` finds a match between F at u and an 80-step rotation of F at v with m ≤ u < v and 2v+2 ≤ length(F 1). The key is `exterior_unspin`, which removes the first rotation even when the two colliding labels have different shifts. This keeps the exterior in the original orientation. The interior alone may be rotated. By `margin_step`, splicing gives a shorter complete cycle of the same parity with the same entire growing-residue stream. No global minimality, fixed T80 return, or absence of T80 returns is assumed.

The [provider record](evidence/orbit-provider.log) compares all 29 contributing rec0 source blobs against [the immutable #546 provider](https://github.com/taco-jpg/p196-algorithm/tree/7cd4361847d9695a02ffc01719909342ce0b1a4f/research/checkpoints/rec0-rotation) and records the SHA256 of every local source and object. Use its verified objects from releases through [Verify12](https://github.com/taco-jpg/p196-algorithm/blob/7cd4361847d9695a02ffc01719909342ce0b1a4f/research/checkpoints/rec0-rotation/Verify12.log) in the rec0 environment described above, after building through Probe. Build dependencies in order. None of the earlier results needs re-elaboration when the matching verified objects are available.

```sh
for name in MergeResidue SpinMargin; do
  prlimit --data=1400000000 -- lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

Successful original receipts are ah01/ah02/[ah03](evidence/attempts/ah03/output.log) and ai01/ai02/[ai03](evidence/attempts/ai03/output.log). Each covers strict Lean 4.19.0 compilation, official checker replay, then imported full type and axiom audits. The five additional public theorems use only propext, Classical.choice and Quot.sound collectively. No aggregate receipt check was run after the two additions. The repository-wide integration gates remain pending.

## Unverified work

The queued Consistent command was interrupted with exit 130 and left no receipt. The exact [source](unverified/W20Spatial/Consistent.lean.in) and [audit input](unverified/AuditConsistent.lean.in) are stored separately. No compilation, replay or theorem claim is made for either. The outstanding obligation is to iterate the checked one-step reduction, then determine whether existence of a matching witness for every finite observation length implies the existence of one fixed complete cycle matching the whole residue stream at fixed m, q and t.

The [direct entry test](https://github.com/taco-jpg/p196-algorithm/pull/547#issuecomment-8174018264) was proposed only. No source was written or run. No search was evaluated, no satisfying complete return was exhibited, and P196 remains unresolved here.
