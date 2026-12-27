# Isolated BackwardFive arithmetic repair02

This inert case prepares one Lean invocation for the reviewed source `946323cfd35a563d550f7890aab0f1a2b296c90c`. Its only source edit adds `omega` after the existing simplification in `backward_pair`. All six declaration types, two definitions, three other proofs and the same original-Q endpoint are preserved. No performance or successful-compilation claim is made before the new run.

## Exact scope

| Item | Bound |
| --- | --- |
| Inventory | 111 source modules |
| Reused cache | 110 checked objects in 52 existing packs |
| Selected import closure | 84 modules: 83 checked parents and one fresh leaf |
| Fresh checks | Two axiom audits, one completion marker, one original-Q endpoint |
| Sole parent | `58c9b3b9d3e055b341713ef08797306e05673d37` |
| Parent tree | `ad435c8f55b265a33855cf4812977bc63f95c423` |

The preceding isolated run returned Lean1 after 1.2724878669999953 seconds with twelve arithmetic goals at line58, two rejected `sorryAx` audits and no object. Its complete saved diagnostic and actual binding are retained. The older BackwardFive and downstream1066 out-of-memory histories are also retained; the new diagnostic does not establish the cause of those older failures.

## Runtime and preservation

The input reuses the exact successful cache authorities separately from the failed sole parent. No dependency is rebuilt and no old failed source is unchanged-replayed. The compiler must match pinned Lean4.19.0 executable SHA256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`.

Limits remain 8GiB address space, 1200 CPU seconds, 1200 wall seconds and one thread for the sole compiler call. The existing workflow keeps its 145-minute compiler step and 175-minute job caps. Stop on the first failed call or audit; no retry. Preserve complete raw results before audit interpretation, full logs, any raw output, quarantined output and successful object packs through the unchanged collector and bounded publisher.

## Activation status

No candidate, branch, job or compiler has been created by this preparation. Root must independently review the exact controls, bind the complete candidate tree and sole parent, confirm fresh branch/run guards, save a unique durable intent and create the named branch once. The proposed workflow triggers only `research/d64b-phase37-backward-five-ci02`; all inherited workflows remain unchanged. Canonical acceptance, main integration, First228 construction and 196 reachability are not claimed.
