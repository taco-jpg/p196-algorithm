> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/PARENTS.md).

# Incoming rows for the paired middle

Use the row R from [the realized family](FAMILY.md), of width 2j+2 with a pair of 16s surrounded by nines. Let V be a hypothetical immediately previous row. Every Lean theorem here uses the namespace prefix `P196.Direct196Nongrowth`.

## Transport on an initial run of nines

`GrowingTenParent.nine_prefix` applies to any admissible V of width M that grows and emits j initial nines. For i<j it gives carry(V,i+1)=carry(V,M−i), and at the cut j it gives

```text
extended(V,M,M−j) + carry(V,j) = carry(V,M−j) + 9·(j mod 2).
```

This is an ordinary equality of natural numbers. It uses the actual two carries and the delayed digit. The proof uses folded_carry_transition, folded_delay_update and folded_emission_overflow from the unchanged LychrelDigitSums provider. The [existing flux_nines](https://github.com/taco-jpg/p196-algorithm/blob/fd858db6bb1e09275652fbd5d8eac1a529422160/research/checkpoints/direct196-global-overflow-carry/P196/Direct196Overflow/NineTransport.lean.txt) takes a Growing parameter with a nongrowing target and an overflow mask via Profile. Our R itself grows. Those hypotheses would be inconsistent with this use.

`GrowingTenParent.even_center_transport` treats M=2j+1. If the next coefficient at j is even, the old central coefficient is identical to it and the exiting central carry equals j mod 2. In particular, `growing_necessary` forces j odd, V[j]=16, both central carries 1 and the actual delayed digit 9 for a growing edge into the paired-middle R. The width 2j+2 is then a multiple of four.

For a nongrowing edge at width 2j+2, `flat_necessary` proves an exact equivalence at the center. The emission at j is 16 if and only if (carry(V,j),V[j]) is (0,8) or (1,17). No outer target is needed for this local equivalence.

## Verification

Use the isolated Lean 4.19.0 and official checker setup in [README](README.md), with GrowingTenFamily available. Exact argv, inputs, output and resource measurements are in logs/GrowingTenParent.*.02.json.

```sh
python3 run.py GrowingTenParent compile 02
python3 run.py GrowingTenParent replay 02
python3 run.py GrowingTenParent audit 02
```

The three checks passed in 5.997, 3.195 and 0.521 seconds. The imported checks apply all 7, 6, 5 and 4 inputs. The first two theorems and flat_necessary use propext and Quot.sound. Growing_necessary also uses Classical.choice. The first rejected source omitted input bounds from a private arithmetic helper and left a nested quotient unresolved. Both the rejected source and the original log are retained.

## Handoff at the owner stop

The physical predecessor proof at `e7175d1ca37cd833bff99f02f90771cf9efddcb8` completed its three original checks. The last already-running check exited successfully. The earlier compile and replay JSON files and both sources are in that commit. The [captured terminal output](logs/GrowingTenPreimages.audit.01.stdout.txt) records the imported audit, its exit 0, unchanged inputs, elapsed seconds, peak KiB and object SHA-256. The full audit JSON was left in the original isolated workspace. No host operation was started to retrieve it after the stop.

```sh
python3 run.py GrowingTenPreimages compile 01
python3 run.py GrowingTenPreimages replay 01
python3 run.py GrowingTenPreimages audit 01
```

`GrowingTenPreimages.parent_flags` states that for j≥3 an admissible parent with prescribed terminal carry b maps to the entire paired-middle R at the correct width exactly when b=0 or both b=1 and j is odd. The growing construction tall_preimage uses propext and Quot.sound. The flat_preimage and parent_flags endpoints additionally use Classical.choice. This proves a physical predecessor criterion, with no claim that 196 reaches such a row.

**Unverified continuation.** GrowingTenParentOrbit and its separate audit are inactive .lean.in files. The last saved edit only annotates the existential binder types. Neither draft has been run. The open numerical obligation is the transfer to first hit six with the stated growth flags and the conditional supplied-196 consequence. The proposed value and phase restrictions have no checked proof in this checkpoint. Previous run records remain available through the branch ancestry. No registry change, catalog gate, merge or all-time conclusion is claimed. This lane has stopped and is available for reassignment.
