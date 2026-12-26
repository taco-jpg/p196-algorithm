# Eighteen/eighteen incoming continuation

Status: complete Lean source and literal full2 imported audit; SOURCE_ONLY_NATIVE_PENDING. P196 is UNDECIDED.

## Mathematical statement

For an admissible predecessor of length L>=3 whose next folded columns begin [18,18,2+f+9v], with f,v binary, the step is nongrowing. Its own prefix is [9,9,1+4v+f*v]. The low carries are [0,0,0,0]; the reflected carries are [0,0,0,z], where z is binary and z+2*f*v=f+v. The actual endpoint applies to the SAME supplied canonical orbit196 row at time k>0 and width W>=4, producing its SAME actual predecessor at k-1, the same width, admissibility, the entire next-column equality, and the stated cuts.

## Proof and exact reuse

The accepted EighteenAffine growing_eighteen_impossible excludes the growing clock. Apply its accepted ng_eighteen scalar twice: each incoming eighteen at cuts0/0 forces input9 and next cuts0/0. The only new scalar is the third cell. Its constraints are a=floor(x/10), 0=floor((x+z)/10), and 2+f+9v+10a=2x+z, with x<=18 and a,z,f,v binary. The four resulting assignments are:

| f | v | x | a | z |
|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 0 |
| 1 | 0 | 1 | 0 | 1 |
| 0 | 1 | 5 | 0 | 1 |
| 1 | 1 | 6 | 0 | 0 |

The Lean proof splits only f/v and closes the arithmetic with omega; no finite computation is asserted as the proof. The saved exploration records304 assignments/four antecedents/zero failures once, without rerunning an old census.

The actual wrapper obtains the full SAME predecessor from the exact accepted helper. Width4 would reflect column1 onto column2, forcing18=2+f+9v<=12, so the wrapper internally derives W>=5 and invokes the accepted width5 interface. The public caller remains W>=4. Nongrowth implies predecessor width L=W. All six reused private declarations are literal accepted donor bytes, with provenance recorded separately.

## Significance and limits

This continues Root95's source-reviewed NineEighteen arm [18,18,2+f+9v] to a narrower [9,9,C] family with C in {1,5,6}, preserving the correlated bit and every existing history join. The scalar alone does not show that an arm occurs, and it does not exclude the entire NineEighteen or S family. The new source is Foundation-only; the donor's accepted native result is reused, but this new module still requires genuine source review and native compilation, same-object replay and full imported audit. It is outside the currently completed six-target acceptance and the proposed remaining-four retry.

## Reproduction

The actual Lean source and audit are in sources/. author_check.js with AUTHOR_INPUTS.json and the existing evidence utilities reproduces the34 static source/API checks. scalar_exploration.js exposes exploreEighteenAffineThird(); its retained result is SCALAR_RESULT.json. No source check constitutes kernel acceptance. No sorry/admit/custom axiom/native_decide is present. Direct original acquisition and proof execution counts for this packet are zero.
