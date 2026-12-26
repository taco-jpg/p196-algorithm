# Actual196: the minimum nonfull A0 centre obstruction

Status: source-only. The new Lean file has not been compiled, replayed, or admitted. Its author audit has 59 data/text checks, 15 manual source/mathematical checks, 和 95 small integer-equation assignments. Independent source review 和 strict verification remain pending.

## Exact statement

Let the same canonical decimal representation d of orbit 196 t have width 2*m+9, with t>=104 和 m>=1. Suppose its first m+5 paired coefficients equal the existing ZeroGapA.target m 0.

The new theorem returns the actual canonical second predecessor f at time t-2, width 2*m+8, final carry1, 和 half-word

    14 :: 14 :: (replicate (m+1) 0 ++ [14,14]).

It also proves Palindrome (orbit 196 (t-2)). Therefore this minimum-width A0 word cannot appear at or before a first palindrome. The target itself need not be palindromic; no final-carry or final-palindrome premise is added to the earlier-palindrome endpoint.

The source has three public endpoints:
- actual_middle_five_impossible
- actual_A0_minimum_predecessor_palindrome
- first_hit_A0_minimum_impossible

## Why this is a centre argument

The exact accepted ZeroGapASecondActual theorem selects f from the same ordinary orbit. It supplies final carry1, head14, 和 the complete old eleven-family rowsZero list. The existing actual-prefix guards remove the four rows starting [14,5,0] 和 the two rows starting [14,14,9]. The head2 row is already incompatible with the retained head14.

At width 2*m+8, reflection pairs positions m+3 和 m+4. The remaining four old rows therefore collapse to the two middle pairs [5,5] 和 [14,14]. This use of reflection is different from the old full-A classification, whose whole second predecessor has width m+5.

For [5,5], choose f's actual ordinary predecessor once. Output outer14 rules out overflow, so its width is again 2*m+8. Keep its complete next-column identity; every carry belongs to that same symmetric predecessor row q.

Suppose the current low carry 和 reflected outer carry are both0. The high quotient equation forces q_i plus the next reflected carry below10, so the next low carry is0. If the emitted coefficient is even, the next reflected carry, bounded by1, must also be0. This propagates through the even outer half.

At the last pair, i=m+3, the two inward ports are one actual carry c at index m+4. An emitted5 would require

    5 + 10*c = 2*a + c,   c = floor(a/10),   c in {0,1}.

For c=0 the first equation has odd left side 和 even right side. For c=1 it forces a=7, contradicting c=floor(a/10). Thus [5,5] cannot have a genuine ordinary predecessor. This is a uniform symbolic induction in m, not a bounded trajectory calculation.

For [14,14], the half-word 和 reflection make the entire actual f profile even. The existing accepted ZeroGapAFirstHit.actual_even_high_head_palindrome theorem applies to this same f: a positive-time actual even profile with outer14 is already palindromic. That old parity result is reused, not replaced.

## Comparison with exact earlier work

ZeroGapAImageWidth explicitly retains the A0 boundary L>=2*m+9. FirstHitReduction retains the same equality in its first-hit frontier. ZeroGapAFull concerns L=m+6 at the target, with second-predecessor width m+5; it does not contain this new centre overlap at width2*m+8. The all-gap inverse list, canonical predecessor adapters, W3 certificate, late14149 exclusion, 和 all-even palindrome result are existing dependencies.

A bounded repository search found no ANonfullMinimumWidth result, but that search is not a global novelty proof. The research claim is limited to this explicit, source-compared centre composition.

Exact prior defining sources:
- ZeroGapAImageWidth: 4f3317f307c3b922ab4778abea36368dc8cbc1e6 / 1458c5b58c9944f572bca39860a3a4efbdc3c13d2995c2fb1cb11b68fc9d9932 / 3365 B.
- ZeroGapASecondActual: 0627fd8413ed702cf77112898a4be969d1be6e7b / 277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8 / 6941 B.
- ALatePrefixExclusion: 8353d6d401ebda27d0cbe1af6ba1ff68e990ae22 / 8c2a5952988c1c5af93f54daf168ce92bdbde4a50a3042174c2747b85ce8d9b9 / 7669 B.
- ZeroGapAFirstHit: 825fad1a624305569a7b32d265788a798c8656e0 / 078d54468523c2db1ae240f5b55a78f5a09787cbfb077207c5ba9089447a1664 / 5241 B.
- FirstHitReduction: 0551f3f099748949f28cbc45284078fb1386d64c / e13de0fd567ab9111b38251e0f81d098f80cede41fc4c389dec2a5662df189ac / 6827 B.

The recovered old BFullExclusion 和 BNonfullMinimumWidth sources already address complete B 和 its minimum nonfull width. Their pending verification dependencies remain explicit. They are neither reauthored nor counted as a new result here.

## Strongest unresolved actual-orbit implication

After the separate source-only ARefinement, an overflowing first-hit A branch has follower0, the same actual predecessor e at t-1 with a complete ShortBlocks word, 和 its actual overflow predecessor f at t-2. The present result rules out only equality L=2*m+9.

The remaining A task is to rule out the full coupled canonical history at larger width L>=2*m+10, using the actual interior word 和 the same low/high carries. An arbitrary locally admissible realization, even with several ordinary predecessors, does not establish occurrence on the orbit of196. The nonfull B route 和 the final carry-zero frontier also remain unresolved. No conjecture verdict follows from this boundary result.

## Immutable artifacts 和 restoration boundary

Source: 2469a8cb50f09ea32b2ebb029336e4d20f58239a / 184edefef16ce137bbe3b3ca486847d5b99e46e62fcee9b5038db3f2fad14f40 / 15535 B.
Provenance: cb64302a4a61978240e9031bfbc48e9ae9ed83b1 / 15fd54c1f34676d35c98c1bc1eeec310c6307363a5d6787f96dea112868d945c / 19572 B.
Author audit: 5ac78f494d03a4ed5f7c0a95e2e86a66a3395106 / d5db75e29831bb35e19b19f73a838d8a731af7679e4546fb5916a4a7f2b21688 / 83853 B.
Closure delta: 45991a112bbc8d0accf40a3edcbf9702ca38192d / 2acf82b71f288b34458fbbd9ffb52c143962c478d03bcc0515db688ca4b251fd / 9710 B.

The new file imports only two historically accepted modules, closing on136 accepted modules/226 project edges. Relative to the earlier ARefinement recovery union, ALatePrefixExclusion replaces AFirstHitReducedCoverage. Its exact source/object authority is known, but its raw object is outside that earlier selected recovery set. Any future strict batch needs a separately reviewed data extension. This note changes no frozen archive recovery, workflow, or accepted registry.

No native execution, Lean invocation, project helper invocation, original rerun, object rebuild, archive decode, commit, ref, or activation occurred.
