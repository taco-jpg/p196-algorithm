# CP297 — verified phase57 pair closure 和 actual53/56 refinements

P196 remains unresolved. This checkpoint concerns the W20ScalarT240 translated-cap model under its original `capsB width rows = true` hypothesis, with `base = 0 ∨ base = 80 ∨ base = 160`. No canonical-orbit-to-cap embedding is assumed. Ordinary196 Entry, OriginalN12, complete cap closure 和 the early-source→SAME-baseQ76 bridge remain open.

Parent: [CP296](https://github.com/taco-jpg/p196-algorithm/commit/20907ba171860f1897cf4166e85ff5bb67eb458d). Coordination: [Issue505](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8075880930). The existing research branch is `research/494839-cp126-source-progress`; main is unchanged.

## New mathematical results

1. **Every admissible cap has actual phase57 pair [8,9].** `Terminal57TwoFullClosed.caps_phase57_two_pair_excluded` removes the entire [8,2] branch, starting with all third-coordinate values in Fin19. Actual phase58/61 head equations force the already accepted restricted range; its existing contradiction applies to the SAME rows 和 inlets. `caps_phase57_nine_pair` then composes this exclusion with CP296's complete [8,7] exclusion. There is no additional third-range or width premise.
2. **The complete remaining phase57 third domain is {0,1,2,3,5,7}.** `Terminal57NineComplete.caps_phase57_nine_complete_profile` retains the full accepted61/65/69 history 和 all four actual57..60 cut3 witnesses. Second61 is6 or8. The exact tuples (third57,H57cut3,H59cut3,second61) are (0,1,0,6), (1,0,0,8), (2,1,1,6), (3,0,1,8), (5,0,0,6), (5,1,0,8), (7,0,1,6), (7,1,1,8). A SAME-actual60 next-column contradiction removes the two second61=4 arms. The old restricted7..10 selector is not used as a complete-domain theorem.
3. **Actual phase53 third4 is globally excluded within the cap model.** `Terminal53FourClosed.caps_phase53_third_ne_four` has only original caps/base hypotheses. The accepted joint53 domain 和 actual carry history force [12,10,4] through actual54[5,1,10],55[7,6,2],56[14,12,4] into the now impossible phase57 pair[8,7]. Independent54/56 ports remain explicit. Its new trace is four cases; the old classifier is reused through its accepted theorem.
4. **Actual53[12,10,5] returns to actual56[14,12,6].** `Terminal53FiveNine.caps_phase53_five_nine_profile` binds actual53cut3=55cut3=0, actual54[5,1,11],55[7,6,3],56[14,12,6], 和 phase57 pair[8,9]. This is a verified return profile, not a whole-branch contradiction.
5. **Actual53[12,14,15] returns to actual56[14,12,6,10] 和 actual57[8,9,7].** `Terminal53FifteenReturn.caps_phase53_fifteen_profile` fixes fourth53/cut4=(1,0) or(5,1), preserves four separate actual53..56 cut4s, 和 forces actual55[7,6,3,5],55cut4=0,56cut3=1. Its separate generic third57 upper bound is proved before applying any restricted selector.
6. **Moving56 third6 with actual57[8,9,7] has a narrower complete inward profile.** `Terminal56SixProfile.caps_phase56_six_profile` gives fourth56 in{1,10}, fifth56 in{2,3,6,7,11,12,15,16}, fourth57 in{3,4,7,8}, actual57cut3=0, second61=6, 和 third61 in{4,8,9}. The actual56 cut4/cut5 和 actual57 cut4 remain distinct. The source-only c913 extension removes the extra phase57 triple premise; its first native outcome belongs to CP298.

All six results concern actual rows in the same original cap instance. None proves that the decimal196 orbit enters this cap model.

## Exact native authority

Twelve new modules passed with 37 public axiom audits. Full multiline audit outputs contain only the standard `propext`, `Classical.choice`, `Quot.sound` dependencies or no axioms. No `sorry`, `admit`, custom axiom, unverified reduction oracle, accepted-module replay or old classifier replay is used.

| Module | Exact source Git blob | Clean audits | Seconds |
|---|---|---:|---:|
| `Terminal53FifteenReturnActual` | `edfdd2e900cc411b50068c336e8227f6ceefa229` | 3 | 2.861748 |
| `Terminal53FifteenReturnAlgebra` | `240dca2e9d19df4415c44d5ac0b7a7f649d93d0b` | 2 | 4.660014 |
| `Terminal53FiveNineActual` | `12707e47411d27fc111f2fb019aba63580a06a16` | 3 | 2.383773 |
| `Terminal53FiveNineAlgebra` | `e7c7e1b0d6ae2bbe381c53e1836ca13abf6dd8f1` | 1 | 0.931127 |
| `Terminal53FourClosedActual` | `44ba55dbeebb283dd693855bbd17bc07b8b71b61` | 3 | 2.768872 |
| `Terminal53FourClosedAlgebra` | `96086c3d781ebc932cb9e043f59f210cbbf114d0` | 1 | 0.711918 |
| `Terminal56SixProfileActual` | `0859641f27df618de65d2ff884f028c966a863ca` | 4 | 2.703204 |
| `Terminal56SixProfileAlgebra` | `ad08a534394ea43a77d75510dc1e7ddd24d680a6` | 6 | 3.324629 |
| `Terminal57NineCompleteActual` | `1c533f372cc121800176e373e0cf6afe73c36408` | 4 | 3.503541 |
| `Terminal57NineCompleteAlgebra` | `eb54c6544f1d699064204a166d5e9ca11c47e766` | 4 | 2.905335 |
| `Terminal57TwoFullClosedActual` | `ea43255a8fc27b4012520bdc5ce2dadd4265e82b` | 5 | 2.798392 |
| `Terminal57TwoFullClosedAlgebra` | `48953dfa6013249c4bec980683959d92b34d7028` | 1 | 3.085887 |

Official Lean4.19, its executable identity, resource limits, source bytes, logs 和 exact original receipts are retained under [root/native](root/native). Author packets preserve their historical source-only snapshots; acceptance is established by the corresponding Root original, not by relabeling a snapshot.

## Interrupted original

The original source025247795a3aba749fdc2e44cd0a1eff7ac83975 was active when the host disconnected. Its session22064 became unavailable. Recovery found its unchanged RUNNING receipt but no final stdout/stderr, no object 和 a zero-byte driver log. No compiler exit, timeout result or acceptance is inferred. The [interruption evidence](root/native/low13_seven_eleven_return_first/CONNECTION_INTERRUPTION.json) preserves that boundary. The following twelve originals were distinct previously uninvoked modules, scheduled after the original1200-second wall limit plus50seconds. A later exact-source verification recovery belongs to CP298.

## Preserved deliverables

This frozen checkpoint contains 221 paths including this README, 13 original records, 11 complete packet directories, actual Lean sources 和 pending source, full logs, source/interface evidence, continuation notes 和 interruption records.

The twelve accepted raw objects were exported once into 23 ordered chunks: 4,530,368 raw bytes; 1,501,374 compressed bytes. [raw_objects/MANIFEST.json](raw_objects/MANIFEST.json) records both identities, order 和 source binding. The exports do not invoke Lean.

[STATE.json](STATE.json) records exact status. [ARTIFACTS.json](ARTIFACTS.json) records file identities. [The continuation](root/research/CONTINUATION.md) contains the actual intermediate arguments, assumptions, remaining proof obligations 和 ownership. CP298 owns all later native attempts; this frozen publication must not be regenerated or its objects reexported.

