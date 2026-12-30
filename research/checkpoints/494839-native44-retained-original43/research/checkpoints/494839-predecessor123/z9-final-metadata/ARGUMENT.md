# V5 fixed-nine actual continuation

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED. All three new modules have zero compiler invocations; there are no new object files or observed axiom lists.

## Public scope

The generic first adapter assumes only the original caps, b in {0,80,160}, width at least11, the exact actual phase21 prefix
[9,5,13,6,8,7,9,13,12,5,9], and actual H21(11)=1.
It retains the actual source and target rows at every crop through phase31.

The original wrapper keeps the original LOW/N12 hypotheses, V=Q21[9]=5, width at least12, the selected Z=Q20[11]=9 branch, and Q36[4]=15. It derives the phase27 exclusion internally from Q27.take9=[14,13,6,4,6,5,2,4,12]. No phase27 premise or free carry is added. The sibling Z in 1..8 branch is outside this packet.

## Same-row carry sequence

Write Hs(k)=highCarry (b+s) Qs k. Let k=H22(11), c=H23(11), d=H25(10), f=H27(9), g=H29(8), h=H30(8).

The exact actual prefixes are:
- Q22.take11=[18,11,6,13,16,15,9,7,5,12,9].
- Q23.take11=[16,11,8,10,11,13,5,17,12,8,2+k].
- Q24.take11=[14,3,18,1,4,7,12,15,5,17,4+2k+c].
- Q25.take10=[8,12,10,5,11,10,9,11,13,12+2k+c].
- Q26.take10=[17,5,1,12,3,2,0,4,8,5+4k+2c+d].
- Q27.take9=[14,13,6,4,6,5,2,4,12].
- Q28.take9=[9,7,13,8,12,10,4,9,4+f].
- Q29.take8=[17,11,12,11,4,5,13,13+f].
- Q30.take8=[15,4,6,3,9,11,7,7+2f+g].
- Q31.take8=[8,10,10,9,13,1,9,eighth31(f,g,h)].

The phase26 output is first obtained at actual depth10; only its take9 is subsequently retained. The phase27 inlet is freshly obtained as H27(9). No identification with H27(10) is made.

The physical phase22 stationary-nine condition remains explicit: Q22[10]=9 and L22(11)=1 imply H22(11)=0 -> H23(11)=1, by the retained StationaryNineTail theorem on the same full actual edge.

## Join to the retained terminal36 carry theorem

The actual prefix fixes Q31[6]=9. The existing original terminal36 carry endpoint therefore selects H31(7)=0, H33(6)=1 and H35(6)=1. The same-row high-carry equation at phase31 depth7 gives
(eighth31(f,g,h)+H31(8))/10=0.
A new sixteen-assignment finite implication forces f=g=1 and eighth31=8.

Thus Q31.take8=[8,10,10,9,13,1,9,8]. The second generic adapter uses that actual prefix, width at least8, and the exact actual inlets at phases31..35. Let a=H31(8), e=H33(7), r=H35(7). It gives:
- Q32.take8=[18,1,2,0,7,3,18,16+a].
- Q33.take7=[10,3,2,7,10,12,16+a].
- Q34.take7=[1,7,4,15,1,6,13+2a+e].
- Q35.take7=[6,8,11,10,7,7,10+2a+e].
- Q36.take7=[13,17,3,1,15,15,4a+2e+r].

Consequently Q36[6]=0 iff H31(8)=H33(7)=H35(7)=0. This packet does not assume or independently establish Q36[6]=0.

## Verification and preservation

There are17 new finite identities, three actual public endpoints, one numeric definition and two profile structures. The107 finite formula assignments consist of83 raw-output equalities,16 selection assignments and8 zero equivalences. All passed a bounded V8 formula diagnostic using the exact Spec normalization and ExceptionalPrefix.partialRaw definitions. This is not Lean verification.

No saved trajectory census was recomputed. The earlier V5 saved data was read only to confirm its broader (V,K) labeling does not separately encode this new fixed-nine history. No prior proof or dependency was compiled or replayed.

The complete source API check found and corrected one authoring error before any invocation: the generic getD_take_before helper requires the full crop bound k<=length, now supplied by hkw after source_length. Exact uninvoked source predecessors and both preparation deltas are retained.

Independent source/API/math/metadata review PASS: 282e6e99c3ea5b4ef77c631716942e4dc6804b3b, complete comparison ba75f733a1affceae5f1d338064f2656e08b234c. All 23 declarations, 13 called APIs, 195 structural checks and 107 preserved formula assignments are bound. All three sources remain NOT_INVOKED; compiler, observed axioms, object files and official acceptance remain pending. The source-only Twelfth dependency must obtain its first successful original object before this dependent scope can compile.
