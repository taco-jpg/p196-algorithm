# Exact earlier seconds forced by head9

Status: SOURCE REVIEWED — UNCOMPILED, UNREPLAYED. P196 remains unresolved.

The [saved Lean candidate](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/P196/W20ScalarT240/Head45EarlierSeconds.lean.txt) proposes `W20ScalarT240.Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds`. Its [registry preview](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/registry/W20Head45EarlierSeconds.json) is excluded from the active verified tree.

For original capsB width rows=true, b in {0,80,160}, and Q45[0]=9, the conclusion is Q43[1]=12, Q44[1]=6, and actual H43(2)=1. Qs always denotes rows.getD(b+s)[]; no unknown rows are equated across laps. There is no B14, row49 or row53 premise.

The proof reuses accepted JointPhysical, PrefixWindowCaps and WidthFive. It projects original42,43,44 edges at depth2, bounds the earlier target second by14, solves the moving44 head equation, and resolves the remaining stationary43 inverse with the same actual suffix carry. Full arithmetic and limitations are in [README](https://github.com/taco-jpg/p196-algorithm/blob/297c141642f066d19520836296e67dd545106834/research/checkpoints/494839-predecessor52/head45-earlier-seconds/README.md).

Compiler runs:0. Official replays:0. Axiom audits:0. No new census, solver, native query, admitted proof or axiom. The draft will count as established only after actual Lean4.19 compilation, same-object official replay, and endpoint axiom audit.
