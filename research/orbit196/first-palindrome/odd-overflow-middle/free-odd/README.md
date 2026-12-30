> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/odd-overflow-middle/free-odd/README.md).

# Odd T240 centre with no prescribed scalar

This construction uses the original rec0 clock and the exact 239-to-0 edge.
The odd residual has length one at times 0 and 3 modulo 4 and zero otherwise.
The constant scalar endpoint of the W20 problem is a separate sufficient target.
Here the extra digit at time 2 comes from the last reflected column. At time 0 the
delayed low digit and the two carries determine the single remaining coefficient.

## Inputs

* [Cycle.lean.in from #546](https://github.com/taco-jpg/p196-algorithm/blob/505508e4ce0916a2df550b6b32d695c1de6f661f/research/checkpoints/rec0-rotation/Cycle.lean.in) supplies `Rec0Rotation.InnerCycle`, `run`, `frame`, `inside` and `cycle_seed` through its original imports. Source blob `042991ebc4383e8ee3ceb3932807562a74fd53ad`, object SHA-256 `de3f67215cec0c42e867359620df00c094682927d5523747115a8a5b8c00b582`.
* [Inverse.lean.in from #547](https://github.com/taco-jpg/p196-algorithm/blob/f49f879c8e395caadc756057b6711c172fb2c9c2/research/checkpoints/w20-t240-spatial-seam/W20Spatial/Inverse.lean.in) imports the genuine `W20Spatial.Link`, `Emit`, `Bind`, and `Step`. Source blob `73e6fee175869ee1bf2dd3bff5098470bd72c02b`, object SHA-256 `8fe3687907c98fe01ff3750637a76d1a0574cad31d546849e9b4ce846db32a35`.
* Both use the repository at `24312e308a8bac32b6d3105f1531c98e688690c3`, Lean 4.19.0 and `lean4checker` at `e11f65c651edd58d68ba260015d2bfde5102cd7f`. No external provider was rebuilt here. Only new scratch modules are checked. The source blobs were compared with the shared checkout by Git object identity.

For each local name restore `NAME.lean.txt` and `NAMEAudit.lean.txt` as the corresponding Lean files.
Use [verify.py](verify.py) with the original pinned import locations or substitute the equivalent paths from the two upstream verification bundles.
The driver writes the actual commands, source hashes, output hashes, LEAN_PATH, return codes and elapsed times to a local logs directory. No passed verification logs exist for this packet. All material is off the active build.

## Status at the first checkpoint

**Source only, no new theorem claimed.** OddEnds failed its first two compilations. In attempt 02 the only remaining error was reducing `Fin.cast` after `List.getElem_finRange`. The queued third attempt was interrupted at the owner’s stop with exit 130. It has no verification receipt. The saved OddEnds adds `rfl` at that point.
[OddPacking](OddPacking.lean.txt) and [OddCycle](OddCycle.lean.txt) are uncompiled dependent proof candidates.

The intended construction extends an arbitrary exterior by each actual spatial link, consumes an odd end using the carry equations, then recovers the exact 30 eight-step edges of `InnerCycle`. No pre-existing accepted cycle is an input.
A proposed constructive instance has repeatable blocks of lengths three and seven with a common initial and final port, followed by two terminal columns. See [candidate data](mixed-candidate.json), stored in center-to-exterior order. The step checks and all-time consequence remain pending. Neither an exterior-to-interior path nor a decimal witness has been found. P196 remains open.

## Exact handoff at the owner stop

The attempted command was `flock -w 900 ../../.p196-lean-queue.lock python3 verify.py OddEnds`.
The first two explicit Lean invocations with `lean -D Elab.async=false -D warningAsError=true -j1 -o OddEnds.olean OddEnds.lean` failed. Attempt 01 had unknown identifiers `List.reverse_singleton`, `two_mul`, `List.mem_finRange`, a substitution failure and residual goals. Attempt 02 exited 1 after 2.499823 s with the following diagnostic excerpt.

```
OddEnds.lean:90:51: error: unsolved goals
p : Profile
i : Fin 240
⊢ Fin.cast ⋯ ⟨↑i, ⋯⟩ = i
```

The native successor can start with OddEnds, then OddPacking and OddCycle in order. The candidate data still need a formal mixed-loop proof and a physical starting border. All endpoint axioms remain unaudited in this subdirectory. The previously checked five endpoints in the parent directory are unchanged.
