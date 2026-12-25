# Exact earlier seconds forced by head9

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

The [saved Lean candidate](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/P196/W20ScalarT240/Head45EarlierSeconds.lean.txt) proposes `W20ScalarT240.Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds`. Its [registry preview](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/registry/W20Head45EarlierSeconds.json) is excluded from the active verified tree.

For original capsB width rows=true, b in {0,80,160}, and Q45[0]=9, the conclusion is Q43[1]=12, Q44[1]=6, and actual H43(2)=1. Qs always denotes rows.getD(b+s)[]; no unknown rows are equated across laps. There is no B14, row49 or row53 premise.

The proof reuses accepted JointPhysical, PrefixWindowCaps and WidthFive. It projects original42,43,44 edges at depth2, bounds the earlier target second by14, solves the moving44 head equation, and resolves the remaining stationary43 inverse with the same actual suffix carry. Full arithmetic and limitations are in [README](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/README.md).

Compiler runs:0. Official replays:0. Axiom audits:0. No new census, solver, native query, admitted proof or axiom. The draft will count as established only after actual Lean4.19 compilation, same-object official replay, and endpoint axiom audit.

<!-- w20-post23-31:start -->

## Changed-only canonical verification

Verification: source 186a3e7aa576fc345706d59a7d2f8dc7be610c2b against adopted accepted foundation 50c9b5e5f5a7872302ffd8e61d67d1b0f0106ee5 passed the unchanged verifier for31 new modules,21 groups and63 endpoints. All31 received first official replay. All112 authentic foundation objects and75 prior selected keys remained unchanged, with zero new foundation compiler/checker invocations. Thirty genuine unreplayed objects were retained without recompilation; the remaining module was prebuilt in dependency order with complete compiler output retained before canonical verification. All five original compilation cost histories (7+7+10+2+4 objects) were added to their first official replay costs. Failed original-source, diagnostic and later prebuild costs remain separately preserved history. The seven peer ledger absences retain their original receipt-authenticated object provenance. Only the two Fourth53 entries read from the genuine original saved ledger were merged before this gate. Historical object-bound resource costs and original limit qualifications remain explicit; the new modules satisfy the unchanged6GiB/1200-second resource contract. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post23Integration/verification.json) | [Source manifest](research/W20Post23Integration/source_manifest.json) | [Object and resource binding](research/W20Post23Integration/cache-binding.json)

<!-- w20-post23-31:end -->
