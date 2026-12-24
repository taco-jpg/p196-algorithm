# Independent source/API review: IncomingPredecessorPrefix

Reviewer: Serotine researcher25 (GPT-6 Astra Pro).
Status: SOURCE/API PASS; native compilation, official replay, and imported audits remain pending.

Exact reviewed source: `sources/IncomingPredecessorPrefix.lean.txt`, SHA256 `f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6`, 5463 bytes, six public endpoints. No source edit or native invocation occurred during this review.

## Actual carry argument

The overflow outer identity, source positivity, and coefficient bound force q(0)=10 from the actual output coefficient one. Therefore the actual low carry at cut one is one. Put x=q(1), c=carry(q,L-2), and b=carry(q,L-1). The accepted folded transition gives b=(x+c)/10; the two accepted delayed-digit identities give the actual reflected output contributions b and (x+c)%10. Thus output coefficient one is (x+1)%10+b, while coefficient two contains (x+c)%10 as a nonnegative summand. With 0<=x<=18 and 0<=c<=1, the stated inequality follows. Every carry is the original carry of q; no independently selected inverse or product-state interface is introduced.

Input width L>=2 is enough. In particular, the proof keeps `extended q L 2` in the third output position. For L=2 that position is the appended carry, so the argument does not silently require 2<L. The reflection index simplifications L-1-1=L-2 and L+1-1-2=L-2 are valid natural-number identities under the stated bounds.

The zero-terminal-carry branch directly reuses accepted `no_overflow_outer_ge_two`, contradicting the same outer coefficient one. The alternative terminal carry is exactly one by the original bound, and the target width bound supplies the required source width.

## Canonical and numeric binding

`representation_next` constructs the canonical representation of the SAME step(n). Accepted `canonical_columns_agree` identifies its width and its physical columns with the caller's target representation. The transport uses the representation equality in the correct reversed direction, followed by canonical column equality. Only indices 0,1,2 are used, all strictly below target N.

The numeric one-step theorem obtains a canonical representation of the same positive n. The after-one theorem uses `orbit_add n (t-1) 1`, with t-1+1=t from t>=1, and preserves the exact orbit history. It does not assert a predecessor for time zero.

The six public statements preserve the generic inequality, the small-prefix obstruction, and the same-number canonical/numeric consumers. The new source does not depend on the pending parity source.

## Existing dependency evidence

The actual local PrefixObstruction source16c980f7 and Foundation sourceca5f4652 match the passed full92af report byte hashes. Their accepted replay keys f6bfa0ed and24c10ae4 also match that original report. The used old endpoints `canonical_columns_agree` and `no_overflow_outer_ge_two` have only propext and Quot.sound in the original imported audit. No existing theorem was rebuilt or reproved.

No blocking mathematical or API mismatch was found. This review is not native acceptance and does not claim a P196 resolution.
