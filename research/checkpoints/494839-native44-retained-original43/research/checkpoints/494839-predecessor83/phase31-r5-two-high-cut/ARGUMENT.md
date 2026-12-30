# Original R5 seventh-two high carry under phase36 fifth15

Status: complete Lean source, independent source review PASS_SOURCE_ONLY_UNCOMPILED_UNREPLAYED, native elaboration/replay/audits pending.

The endpoint retains original caps, the independent offset `b=0`, `80` or `160`, actual31 prefix `[8,10,10,9,13]`, actual27 prefix `[14,13,6,4,6]`, actual25 prefix `[8,12,10,5,11]`, actual23 seventh coefficient5 and actual36 fifth coefficient15. It excludes only the conjunction of actual27 seventh coefficient2 and the actual inward carry `H27(7)=1`. It is not a whole R5 or A3 exclusion.

## Existing actual-row input

The reviewed R5 seven-tuple cover supplies width at least10 and pairs actual27 seventh2 with actual26 seventh0 in both relevant tuples. Its carry conclusion at depth6 is not selected or used by this proof. The existing Remaining and AForwardSixth APIs give actual25 sixth10 with `H25(6)=1`, actual26 sixth2, actual27 sixth5 with `H27(6)=0`, actual28 sixth10 and actual29 fifth4. The exact original25 and27 depth6 edges yield:

- actual26 prefix `[17,5,1,12,3,2]`;
- actual27 prefix `[14,13,6,4,6,5]`;
- actual28 prefix `[9,7,13,8,12,10]`.

The accepted earlier-history API supplies actual30 prefix `[15,4,6,3,9]` and the same actual29 prefix. All coordinates below refer to these same caps rows.

## First forward column selects one shared phase36 tuple

Actual27 seventh2 with `H27(7)=1` emits actual28 seventh5. The moving28 edge then emits actual29 sixth6. Actual29 emits actual30 sixth `12+H29(6)`. The original30 clock-one formula has preceding coefficient9; it emits actual31 sixth `2+H29(6)`.

The shared original31-to36 profile leaves actual31 sixth1,3,5 or8, correlated with its original carries and later prefixes. Therefore the only compatible tuple has:

`H29(6)=1`, actual30 sixth13, actual31 sixth3, `H31(6)=1`, actual32 sixth8, actual33 fifth15 and `H33(5)=0`.

## The following column contradicts the same actual33 carry

Write `X=Q26[7]`, `C=Q27[7]`, `B=Q28[7]`, `A=Q29[6]`, `S=Q30[6]`, `V=Q31[6]`, `U=Q32[6]`, `T=Q33[5]`. The original moving positions are retained: source28 depth8 targets29 depth7, and source32 depth7 targets33 depth6.

1. Actual26 seventh0 gives the exact eighth-cell equation
   `C=X%10+(0+(X+H26(8))/10)%10`.
   Since `X<=18` and `H26(8)<=1`, `C<=10`. This uses no choice of `H26(6)` or `H26(7)`.
2. The original recurrence for `H27(7)=1` gives `C=9` with `H27(8)=1`, or `C=10`. The actual27 eighth output `B` is9,0 or1. The ninth-coefficient crossing is preserved.
3. The actual moving28 formula is `A=B%10+(5+(B+H28(8))/10)%10`. The original recurrence for `H29(6)=1` removes the outputs5 and6, leaving `A=14` or15. Both inward-carry choices at `B=9` remain until this conclusion.
4. The original29 edge gives `S` in8,9,10,11. The exact original30 clock-one formula is `V=(S+1)%10+(13+(S+H30(7))/10)%10`. Its possible values are12,3,4,5,6. The recurrence for actual `H31(6)=1` selects `V=12`.
5. Actual31 emits `U=4` or5. Actual moving32 with preceding coefficient8 gives `T>=12`.
6. The shared phase36 tuple gave the actual `H33(5)=0`. Its original recurrence is `0=(T+H33(6))/10`, contradicting `T>=12`.

Six structural helper declarations are complete exact copies from reviewed source `d6fb494bbf9c5458c0b001711dc767c68646d296`. Eight new isolated scalar lemmas prove the numeric implications above; the full public adapter obtains every equation and carry bound from the same caps rows. The module adds no arbitrary inward carry, free width premise, accepted-source reproof, solver enumeration or tail theorem.

## Verification boundary

Source text, declaration identities and dependency signatures are saved for independent review. No Lean/compiler/checker, kernel replay, source census, archive acquisition, object-key calculation, cache/ledger mutation or ref change was performed for this packet. Existing accepted191 metadata is used only to record the status of already accepted imports. The frozen Fresh4 and current26 cohorts are unchanged.
