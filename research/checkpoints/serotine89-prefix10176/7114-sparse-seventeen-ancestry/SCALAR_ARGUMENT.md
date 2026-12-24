# Sparse ancestor scalar proof fragments

Status: SOURCE_ONLY_UNCOMPILED. Independent algebra check passed for all six requested implications. No native Lean/checker invocation, seed search, or external publication occurred. The consumer must bind every scalar equation to its original A/B row 和 carry cut.

## B ninth fourth-coefficient case

`b9_sparse` uses0=(S+b)/10, hence S≤9. Its emission is X=S+9. X=14 or16 therefore gives exactly(S,X)=(5,14) or(7,16).

## B eighteenth fourth-coefficient case

`b18_sparse` retains e=(S+b)/10. For e=0, S≤9; S=9 would give X=8, so X=14 or16 leaves(S,X,e)=(5,14,0) or(7,16,0). For e=1, S+b≥10. The boundary S=9 would give X=9. For10≤S≤18, the emission simplifies to X=S, leaving(14,14,1) or(16,16,1). Treating e as an independent bit would lose the required quotient correlation.

## A639 with low carry0

`a639_low_sparse` retains1=(T+a)/10. The boundary T=9,a=1 gives S=9, outside{5,7}. For10≤T≤18, the emission is S=2T+a-20. Therefore S=5 gives(T,a)=(12,1), while S=7 gives(13,1).

## A639 with low carry1

`a639_high_sparse` has the same high quotient. The boundary T=9,a=1 gives S=0. Otherwise S=2T+a-19. Thus S=5 gives(T,a)=(12,0), while S=7 gives(13,0).

## A6314

`a6314_sparse` has0=(T+a)/10. The boundary T=9,a=0 gives S=9. Otherwise S=2T+1+a, so S=5 gives(T,a)=(2,0), 和 S=7 gives(3,0).

## A689

`a689_sparse` has T+a≤9, so its emission is exactly S=2T+a. With a≤1, S∈{5,7,14,16} gives respectively(T,a)=(2,1),(3,1),(7,0),(8,0).

## Source contract

The sole import is `P196.Foundations.LychrelDigitSums`. Namespace: `P196.Prefix10176.SparseSeventeenAncestry`. Exactly six private declarations occur, in the requested order. There are no public theorem endpoints. Parameter orders are(S,X,b), (S,X,b,e), then(T,S,a) for each A helper. Proof hypotheses follow the requested bound, quotient, emission, case-set order. Every proof-hypothesis binder starts with an underscore, preserving strict unused-variable lint without disabling it. The source uses ordinary constructors, case splitting, 和 omega.

All conclusions are conditional scalar implications. No feasible scalar assignment is asserted to extend to a canonical decimal word or a complete ordinary trajectory. The parent owns physical transport, the public branch-linked theorem, the expanded audit, 和 the separately coordinated native gate.
