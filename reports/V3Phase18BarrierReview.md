# Independent semantic review: phase18 correlated absorption barrier

Reviewed draft blobs:
- EighteenBarrier.lean: 7ff53f0b569c073ae3cc6f97479893745118f4a7
- TerminalRoute.lean: 5355bd0c175b19b42efcdcf0234ebe9a4e295aeb
- OriginalSuffixFrame.lean visibility-only replacement: 0c6ad1775a6e90b2a95c2f9da3e756f1329c477f

Status: semantic review passes; compilation 和 fresh official replay remain with the root batch. This review starts 没有 independent gate.

## Complete original equation

EighteenBarrier.no_original_zero_trim_equation concerns the complete original mwNextJ operator, not only a terminal-word approximation. At t%6=0 its bounded outside A++[x],1<=x<=4 has lowCarry0, which is the actual opposition required by rightCarry1. The proof applies the existing even_raw_correlated theorem with the actual source cap
[1,16,9,11,1,13,17,6,9,5].
The finite data certificate gives capNext
[11,8,7,2,3,5,12,14,15,14]
和 actual port [6,2,5].

The generic terminal image is exact:
evenPrefix t (A++[x]) sourceStem 5
= Recharge.leftPrefix t A x ++ [x+4].
The final cap coefficient5 forces exitLow0 for every phase because the preceding complete normalization exit is at most1. Thus the reverse inlet to the outside is exactly1. On the source terminal1..4 the final low carry is0; the two last output digits are3 和 x+1. Their sum is x+4 in5..8.

The desired complete correlated absorption requires the outside suffix dual[6,2,5]=[13,16,12]. Its last coefficient12 cannot equal x+4. The proof cancels common complete U, neutral 和 cap factors from an assumed whole-word equality before using that terminal contradiction.

This excludes the displayed zero-trim target with unchanged neutral q 和 capNext++actualPort. It asserts 没有 impossibility for other trims, different neutral allocation, internal relocation, uncorrelated targets, or all-time ordinary continuation.

## TerminalRoute scope

The source guard remains the complete finite prefix A++[r,9,9],10<=r<=18. Existing SuffixSupply.source_final_terminal supplies a bounded Q with finalStem=Q++[15]. OriginalSuffix.odd_factor 和 even_factor preserve actual normalization exits of the entire preceding stems. There is 没有 guessed future carry sequence.

The exact terminal calculation is:
15 -> 11+actualCarry in[11,12]
   -> terminal in[10,11]
   -> terminal in[1,4].

The displayed three operators match the concrete phase15..17 candidate:
- phase15: source cap [12,7,5,4,8,6,6,7,4,5,5], exitLow0, hence odd inlet1;
- phase16: cap [4,15,10,8,16,12,12,14,8,10,10], exitLow1 和 last10, hence even parameter18-10=8 with reverse inlet0;
- phase17: cap [14,10,7,9,15,10,6,8,13,9,2], exitLow0, hence odd inlet1.

The phase17 capNext begins9. Canonical correlated regrouping refunds TWO neutral symbols 和 leaves the outside prefix unchanged after the ordinary one-V trim. This accounting is required in any subsequent physical join.

The reviewed TerminalRoute theorem describes the exact displayed-input operator composition; it does not yet establish physical reachability through all three edges. The complete cap identities, actual odd LEFT ports, low opposition, accepted ordinary edges 和 counters remain obligations of the physical join. It is correct that guarded_source_barrier itself requires 没有 LEFT-port premise: it proves failure of the next equation at its displayed input, without asserting that input has already been reached.

## Dependency change

An exact string comparison with the prior verified OriginalSuffixFrame source confirms that the replacement only removes private from odd_factor 和 even_factor. Statements, proof terms, data tables 和 existing endpoints are otherwise unchanged.
