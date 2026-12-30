# A sharp ordinary-decimal shield for the 160-step rec0 return

Label: LEAN-VERIFIED.

## What this closes

The published [`P8UniversalPump`](universal-insertion-and-return-criterion.md) proves exact ordinary normalization and a one-reference all-time criterion with the conservative reserve q>=T. The sharper two-inlet protected-prefix argument in `reports/certificates/finite-core/p8-reference-width-conditional-all-time-lift.md` was a paper proof. This package formalizes that argument for arbitrary bounded central words, verifies its 160-step q8 instance, and proves exact equivalence with the previous q160 target. The underlying insertion mathematics is attributed to `reports/bands/guarded-shells/universal-pump-lemma.md`; its Lean version is imported. The existing rec0 cap and tile tables are imported without duplication.

## Complete one-step semantics

Let `frame(p,C)=p ++ C ++ reverse(p)`. The centre C may be any finite word with coefficients at most 18. It may be empty or nonsymmetric. Normalizing the low prefix p gives digits A and an actual carry into C. Normalizing C gives digits D and an actual inward high carry u; the proof establishes u<=1. Normalizing reverse(p) at that u gives high digits H and overflow g<=1.

For g=0, the normalized digit word is A++D++H. For g=1, write H=a::R; the same complete word is A++(D++[a])++(R++[1]). Thus the two outer digit blocks have equal length in either case. Their paired coefficient word has the exact form `frame(branchPrefix(p,u), E)`, including the actual centre. The g=0 case explicitly checks the last digit is nonzero, so this describes canonical digits rather than a padded numerical representation.

`PrefixStep p q` checks that q prefixes both inward-carry branch outputs. `prefixStep_sound` proves that every bounded C produces a full daughter `frame(q,E)` with bounded E. No unspecified carry is silently fixed. Because the proof starts from an explicit disjoint frame, an additional midpoint-distance or centre-length hypothesis is unnecessary.

## Concrete shield and raw return equivalence

The initial protected prefix is B0 followed by eight copies of W0, of length 199. The finite certificate has 161 states and 160 edges. Every edge passes the two-inlet predicate; every state retains the exact phase cap followed by one tile. The final protected prefix has length 69. Certificate rows use the existing phase words and 161 cut lengths, rather than a second copy of the phase tables. All finite facts are checked by kernel reduction. The 160 edge checks are split into 20 modules of eight consecutive steps so the independent checker can replay each proof within its memory budget. The aggregate statement still quantifies over every edge and every state.

Induction gives `RawShield 8 160`: for all bounded C, all q>=8 and all n<=160, the complete `wordIter n (template 0 q C)` equals the correct-phase one-tile template with a bounded residual centre.

The general lift adds the same k tiles to both sides of each shielded trajectory. It uses the existing exact pair-step theorem and cancellation of raw lists. It never infers raw coefficient equality from numeric value equality. Consequently, for every bounded C,

```lean
(wordIter 160 (template 0 160 C) = template 0 162 C) ↔
  (wordIter 160 (template 0 8 C) = template 0 10 C)
```

The smaller reference is equivalent on precisely the same centres. The general all-time theorem reuses the finite shield after each returned block, whose exterior reserve never decreases. Existing canonical numeric semantics identify every word iterate with an ordinary reverse-and-add iterate. Safety uses the existing theorem about an odd coefficient in the paired normalized successor, covering every intermediate ordinary time.

## Exact remaining obligation

```lean
theorem sharp160_return_suffices (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (hret : wordIter 160 (template 0 8 C) = template 0 10 C) :
    0 < val 10 (template 0 8 C) ∧ Lychrel 10 (val 10 (template 0 8 C))
```

No C satisfying hret is supplied. For the saved length 50 symmetric-centre target, raw coefficient words shrink from 6528→6608 to 448→528. These are raw coefficient lengths, not asserted decimal digit counts of the numeric seed. The standard SAT encoder already eliminates the known prefix. Its q8 and q160 instances produce the same clause stream, so this proof does not improve that solver's formula size or settle the earlier timeout. No identical query was rerun or counted as new mathematical coverage.

The package does not claim q8 is optimal among all possible shield proofs, does not change the existing period 80 exclusion, and does not supply a decimal witness, a conclusion about 196, or a disproof of decimal existence.

## Verification

Verified with Lean 4.19.0. The unmodified repository command `python3 tools/verify.py --changed d6468b6871c41af419d9a2405004e787e6c200dd` passed: 25 changed modules compiled, every module independently replayed, and all 86 registered theorem endpoints passed the axiom audit. The documented `LEAN4CHECKER` override dispatched the pinned official checker (tag v4.19.0, commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`) sequentially across modules; no module or failure was skipped. Independent semantic cross-reviews covered the complete package, including a separate reviewer for the lift. Only propext, Classical.choice and Quot.sound occur. No placeholder, custom axiom, native decision bypass or unverified solver verdict is used as a proof premise.
