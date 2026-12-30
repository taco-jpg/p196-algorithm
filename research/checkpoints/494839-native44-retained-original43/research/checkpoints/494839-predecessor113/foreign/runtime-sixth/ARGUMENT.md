# Conditional original phase31–36 sixth relation

## Result

For the same original rows, capsB, base b in {0,80,160}, width at least8, the exact first-tuple profile, phase31 firstsix [8,10,10,9,13,1], 和 x=Q31[6] in {5,6,7,9}, the compiled theorem gives exactly two alternatives.

1. x=7, H31(7)=1, H33(6)=1, Q32[6]=15, Q33[5]=9, Q34[5]=0, Q35[5]=1, 和 Q36[5]=2+H35(6).
2. x=9, H31(7)=0, Q32[6]=18, Q33[5]=12, Q34[5]=5+H33(6), Q35[5]=6+H33(6), 和 Q36[5]=12+2*H33(6)+H35(6).

Consequently Q36[5] in {2,15} is equivalent to:
(x=7 和 H35(6)=0) or (x=9 和 H33(6)=1 和 H35(6)=1).

The source retains the extra-carry predicate explicitly. It makes no unconditional {2,15} claim. In particular, the useful actual conclusion x in {7,9} is already available without that predicate.

## Actual scalar bridge

Set c31=H31(7), c32=H32(7), c33=H33(6), c34=H34(6), c35=H35(6). The actual partial edges at phases31,32,33,34,35 give:

- y=Q32[6]=x%10+(x+c31)%10.
- z=Q33[5]=y%10+(3+(y+c32)/10)%10.
- u=Q34[5]=(z+1)%10+(z+c33)%10.
- v=Q35[5]=u%10+(1+(u+c34)/10)%10.
- Q36[5]=v%10+(v+c35)%10.

The actual high-carry step identities, together with the supplied first tuple, give (x+c31)/10=0, (z+c33)/10=1, 和 (v+c35)/10=0. Every c variable is bounded by1 using its original partial edge. All row prefixes 和 getD operations are tied to the same rows/base; the moving phase32 edge includes the exact one-position drop.

The finite scalar lemma ranges over Fin19 和 five Fin2 variables. Kernel decision proves the two alternatives 和 the iff. No row-list reachability or saved-state census is invoked.

## Interfaces

caps_first_tuple_sixth_relation accepts the explicit original first-tuple profile.
caps_phase31_n12_phase36_sixth_relation obtains that exact profile from the already compiled Terminal20TwelvePhase36Profile front-end, preserving its original phase31 state-membership 和 phase36 fifth15 premises.
caps_phase31_n12_phase36_sixth_pair_iff exposes only the precise additional carry condition.

The direct import is source8d09b16d6f561a741923450b2cf86898c63dc3e4. Original imported objects were read by Lean; none was rebuilt or replayed.

## Qualification 和 preserved history

Attempt01 failed at one getD notation-normalization goal after8.335313488001702 seconds. The complete original source, log, runner 和 execution receipt remain under history/attempt01. Its emitted sorryAx diagnostics belong solely to the failed attempt; no original object was produced or accepted.

Attempt02 adds one explicit change line, with a complete byte inverse. It passed after8.087616937998973 seconds. The finite lemma has no axioms; all three actual theorems report only propext, Classical.choice, Quot.sound. Bounds remained1200 seconds,6GiB address space, one thread.

The executable previously reported Lean4.19, but its distribution is unauthenticated. This result is qualified local compilation, with canonical acceptance=false. The original successful object is retained losslessly, including a gzip/base64 envelope with exact raw SHA/Git identity. No official cohort, ledger, key, native replay, archive acquisition, or original proof source was changed.

The saved scalar diagnostics are explicitly relaxations of full capsB. Their extra possible outputs are not claimed as full cap counterexamples.
