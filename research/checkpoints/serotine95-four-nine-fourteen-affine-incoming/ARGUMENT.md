# SAME-canonical FourNineFourteen predecessor cover

Status: actual paired Lean source/full imported audit saved at a17ea66809b73139a52e3fedfd2926dd82545426; author static checks pass. Genuine independent source review 和 native verification remain pending. The statement is a necessary predecessor cover, with no occurrence or global exclusion claim.

## Exact caller 和 witness

For bits b,f,v, positive k, W≥4, 和 canonical digits d of orbit196 k, assume the first three folded columns are [4,9+5b,10+2v+(1-b)fv]. The full15-caller public theorem returns the SAME canonical predecessor a of orbit196(k−1), its admissibility, L≥4, exact nextWidth=W, 和 the complete equality of every output column with d.

At W=4, reflection equates columns1 和2. If b=0, column1 is9 while column2 is at least10. If b=1, column1 is14 while column2=10+2v≤12. The source derives W≥5 internally, then calls the byte-exact accepted canonical predecessor adapter. No width premise is silently added to the public theorem.

## Nongrowing branch

The outer output4 forces predecessor column2, low carry0 和 reflected carry0. For the second output9+5b, the two bit cases give input4+3b, next low carry0, 和 next reflected carry1−b.

The third output10+2v+(1−b)fv then gives input5+10(1−b)+v, low carry1−b, 和 reflected carry(1−b)fv. Thus the predecessor prefix is [2,4+3b,5+10(1−b)+v], its low cuts are [0,0,0,1−b], 和 its reflected cuts are [0,0,1−b,(1−b)fv]. Its width is L=W.

## Growing branch

The outer output4 forces predecessor column13 和 low carry1. The second output cannot be14: after the outer cell the two emitted residues sum to at most13. The Lean scalar proof retains the exact quotient equation while splitting b 和 the reflected bit. It yields b=0, predecessor column5+9e, 和 low carry e.

The third cell uses the SAME reflected cuts e,h,r and the SAME low carry e. Its exact backward quotient 和 emitted residue give input5+2v+fv+9h 和 low carry h. The complete prefix is [13,5+9e,5+2v+fv+9h], low cuts[0,1,e,h], reflected cuts[1,e,h,r], with e,h,r bounded bits. Its width is L+1=W. No additional restriction or arbitrary replacement of those actual carries is introduced.

## Proof construction 和 reuse

Eight structural declarations are exact accepted ReturnedNine text reuse through NineNine c87. The two head helpers are exact3990 text reuse and retain source-only/native-pending provenance. Four new scalar proofs split the bounded bits, explicitly construct each conjunction, then simplify closed arithmetic and invoke omega on the remaining atomic goals. This avoids relying on omega to finish a residual conjunction after simplification.

The new profile lemmas preserve all actual carry evaluations. The public wrapper preserves one canonical witness and every column join before splitting the final carry0/1. Small-width index overlap remains enforced by the actual carry equalities.

Root95's single new diagnostic at cafc641873d907a65053993866f9872df2b07cab is retained as separately attributed evidence:2432 tests,16 target/clock rows,40 retained prefixes. This formalization did not rerun it or an older census. Those local rows do not establish central consistency or actual196 occurrence.

## Significance 和 remaining obligation

This is the next necessary incoming edge for the nongrowing arm of the NineNine cover. It keeps the original b,f,v correlations while forcing b=0 in the new growing arm. Composition with an actual caller, genuine source review, and strict native compilation/replay/full imported audit remain separate obligations. The current four-module/full8 native gate is unchanged.
