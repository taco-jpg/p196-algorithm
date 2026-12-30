> **English reading copy.** This is a translated presentation of [the preserved source](CHECKPOINT.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Exact two-track nongrowth adjacency

## Verified mathematical scope

Original `P196.Agent9.InverseFibers.Local` is unchanged. Two successive columns share both actual carry states. Each column has two Local transitions, with the second output coefficient at most 9. `adjacent_local_compatible` proves the necessary relation `Compatible x w`.

The 15 scalar labels are `{0,1,2,4,5,6,7,9,10,11,12,14,15,16,17}`. Kernel-checked counts give 169 Compatible ordered pairs and 56 incompatible ordered pairs inside the scalar alphabet. These counts describe the necessary table; they do not assert realization of complete histories. `(2,9)` is explicitly excluded.

Classes: A={0,1,4,5,6}; B={2,7}; C={9}; D={10,11,14,15,16}; E={12,17}. Allowed successors are A→all, B→A+B, C→A+C+D+E, D→A+C+D, E→A+C.

`path_pair_adjacent` consumes TWO ORIGINAL complete inverse Path proofs, the SAME intermediate word, arbitrary original initial carry states, and a final all-position coefficient bound≤9. Its conclusion checks successive positions, not every pair of positions. The original Path has even-center carry matching. No odd-center or canonical196 claim is implicit.

## Evidence

Basic, Paths, Constraints, Words, Profiles, NineRuns and NineRunProfiles passed Lean4.19 compilation, official same-object lean4checker replay at e11f65c651edd58d68ba260015d2bfde5102cd7f, and imported endpoint axiom audits. Exact source/object hashes, commands, exit codes and genuine logs are in verification.json. Sources use .lean.txt here to keep checkpoint drafts outside the canonical active source registry. Same-object compiled bodies are preserved under objects/. The monolithic initial certificate exited137; its failed log remains preserved. The replacement uses small kernel-checked incoming/outgoing tables.

This is standalone source-bound acceptance. The full repository changed-source gate and canonical catalog integration remain pending at this checkpoint.

## Computation and remaining obligations

The original bounded product experiment is reproduced by `python3 enumerate_product.py`; product.json records every witness edge. Its 166-edge count and reachability calculations remain computational observations at this checkpoint. No original project graph census was repeated.

Words.lean.txt contains the checked even-mirror ActualFiber consumer. Profiles.lean.txt contains checked complete physical-profile, canonical ordinary-word and actual196 consumers, including odd widths. Separate exact receipts are retained in profiles-verification.json. The hypothesis is three consecutive actual nongrowth steps ending at a palindrome; no first-hit minimality is assumed. NineRuns and NineRunProfiles passed their strict compiler, official same-object replay and imported audits. The exact18-endpoint packet is neutral_run_manifest.json; its initial replay137 and failed source attempts are retained. Positive nine runs retain the same endpoint carry states; the actual196 consumer excludes an earliest-row pattern12,9^k,0 or12,9^k,1 for k>0 under the explicit three-nongrowth hypotheses. A compatible pair is not sufficient for a complete history. No actual196 first-hit exclusion or P196 resolution is claimed.
