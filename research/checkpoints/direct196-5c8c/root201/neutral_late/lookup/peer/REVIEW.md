# Distinct complete source/API peer: BRequestedInvariantLookups

Status: SOURCE_ONLY_UNCOMPILED. Selected source523d7800163fbdbd423f8448034997a9c4cc3d28; fullb6086c28abdb8a952fde29f43dbb3b57af5d84cb; imported41b4a1d6c533df8a99934b39ebd9bd345ddbc65f; plance600b51f9782bba687943f0ec4abb2db29c34d5.

The reproducible checker passes78 checks with0 failures. This is a distinct consumer review, not native compilation or kernel acceptance. The reviewer authored the imported early-head helper; its separate independent review is49653621802fe374d2650df0cae8d0b96205990c (35 checks,0 findings).

## Mathematical and API review

1. The two previous requested lookup declarations are byte-exact relative to604b9758f04df3db6655a0aad840832c26088f59. Their meanings remain existing-invariant membership/absence; membership does not assert actual occurrence.
2. The four RequestedAbsentHeads values exactly match the four absent lookup conjuncts. The private lookup theorem uses the correct projections in order.
3. The late branch calls the accepted late_prefix_mem on the SAME t,W,d,can and the derived100<=t premise. Its .2 is the membership fact for exactly the word supplied by the caller.
4. Unfolding Forward.Mem and rewriting the exact missing lookup reduces membership to the impossible Boolean equality, matching the existing accepted exclusion pattern.
5. The early branch uses actual_early_head_eq on the SAME canonical representation, with t<100 derived from the time split. It does not replace the canonical row or assert an independently reconstructed orbit.
6. The only new early finite claim is absence of the four requested heads from the original100 accepted rows. Reading those exact rows confirms the new predicate. Existing canonical and orbit-step proofs were neither regenerated nor replayed.
7. Both bit families exhaust r<2 using r=0 or r=1 and reduce to the matching literal membership proofs. The published binder bitCases avoids the previously corrected reserved-word name.
8. The generic actual exclusion has no width/time guard beyond Canonical and the requested prefix membership. The family callers add only r<2 and their stated prefix.
9. All five complete public theorem types and the full public definition body are represented in the full audit; source/full/imported query counts are0/5/5.
10. The complete existing tree was read from both data files plus the top-tree file46db660016cf59b08212b170d08a1fcf6f1dd273:4179 leaf keys plus15 top keys,4194 unique keys total. All nine requested lookup values agree. This is a direct read-only data check, not a regenerated invariant or closure proof.
11. All27 original provider rows are literal copies of the selected early-helper plan7add0354a1a06225923e1b87b98ffe995af41769. The pending early helper is exactly its previous target, with null object and uncompiled status.
12. The selected dependency graph has29 nodes and45 project edges, all reachable and topologically consistent. Standard Lean/Std imports remain explicit external roots.

## Checker correction and limits

The first checker draft mistakenly traversed standard imports as project nodes, causing a JavaScript TypeError before a result was produced. The final checker filters only P196 project edges for traversal/counting while preserving full literal import lists. No Lean source or audit was edited. The selected source has no sorry, admit, custom axiom, or native_decide. No Lean parser/compiler/kernel ran, no provider proof replay occurred, and no native activation is requested by this review.

Significance: all four previously late-only absent heads now have actual-orbit exclusions for every canonical time, subject to eventual Lean verification of this new consumer and its pending early-head helper. This closes exactly the time-bridge obligation; it does not resolve P196.
