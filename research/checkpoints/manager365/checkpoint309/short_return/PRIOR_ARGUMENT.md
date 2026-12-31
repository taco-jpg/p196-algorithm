# SAME short-exit return constraints

Status: SOURCE_ONLY_UNCOMPILED. No host, Lean process, provider replay, fixed-width sweep, or ref mutation was used.

## Selected result

The original nine-input theorem retains the entire selected boundary result as its first conjunct. Its explicit old existential body is also retained literally, with a new consequence attached to the SAME returned w/W. All a/r/u/v predecessors inside that body remain unchanged. The q3=1,6,15,18 arms remain present; the new consequence is guarded by q3=10.

The new consequence derives the initial paired prefixes h=[3,4,9], p=[6,9,9], g=[13,9,9] from existing fields. It also derives W>=29 from the existing age110 hypothesis and the SAME canonical word at t-5. For every supplied first exit j=3+k, supplied preceding nine band, and supplied FirstGReturn at returnIndex, it concludes

    2*returnIndex <= W  or  returnIndex = W,
    returnIndex + 1 != W.

No return is selected again. RetainedPostReturn is produced at exactly the supplied index by the existing same_post_return theorem.

The further short-exit clauses apply when j=7 or j=8. Thus they apply to both retained a6=14/r6=4 cases, k=4 and k=5. They do not assert that either complete short arm is impossible.

## Internal seed supply

Output349Digits gives the actual low/high digits of d. With P=W+1 these yield h0=3, h1=4, h2=9. The retained q3=10 record already gives h3=p3=g3=9.

The forward h carries through cut4 are zero. The actual nongrowing h-to-p equation at index3 is

    9 + 10*beta_h3 = 18 + beta_h4.

The actual carry-bit bound forces beta_h3=beta_h4=1. The reflected recurrences then give beta_h2=1 and beta_h1=0. The h-to-p equations at0,1,2 give p0=6,p1=p2=9.

The forward p carries through cut4 are zero. Its corresponding index3 equation forces beta_p3=beta_p4=1. The reflected equations give beta_p2=beta_p1=1. The p-to-g equations give g0=13,g1=g2=9. No arbitrary reflected bit is fixed without these recurrences.

The full supplied band starting at3 supplies every remaining positive index before j. Thus the prefix premise of first_return_reflection is internal to the original-nine attachment.

## SAME width

The accepted numeric196_width_bounds theorem at t-5 supplies an auxiliary canonical representation with width K and t-5+11<=4*K. canonical_unique identifies that K with the supplied W; the returned w is never replaced. Since110<=t, 116<=4*W, hence29<=W.

For j=7 or8 this implies2*j<W. The short exits themselves are strictly before either center. A later first return may still be at either true center; those cases are retained below.

## Reflection of the first return

FirstGReturn gives g(returnIndex)>=10 and zero outgoing g carries from j through returnIndex-1. Every coefficient in that interval is therefore at most9.

Let mirror=P-1-returnIndex. If mirror lies at or after returnIndex, then2*returnIndex<=P-1=W. If it lies strictly before returnIndex, it cannot lie in the zero-carry interval, since symmetry would place the same high coefficient there. It cannot lie in the positive pre-exit prefix, whose coefficients are all9. Consequently mirror=0 and returnIndex=W.

The same alternative, together with1<=j<returnIndex, excludes returnIndex+1=W. This excludes the penultimate boundary by a supplied-row argument. The old full PostReturn result, including its original boundary alternatives, is retained rather than rewritten or weakened.

## Terminal return remains open

When returnIndex=W, symmetry and the derived seed give

    h(returnIndex)=3, p(returnIndex)=6, g(returnIndex)=13.

The original zero-carry interval now extends to W. Since2*j<W, the actual reflected inlet immediately after the exit is forced:

    carry g (P-(j+1)) = 0.

For every central index j<i<=W-j, all four g carries in the growing column equation are zero:

    carry g i = carry g(i+1) = 0,
    carry g(P-i) = carry g(P-i+1) = 0.

With R=nextColumns g P, the exact equation and full SourceGuard therefore imply

    R_i = g_i + g_(i-1),
    g_i + g_(i-1) <= 14,
    LowGuard (g_i+g_(i-1)) (carry R i) (carry R(P-i)).

Both g coefficients are at most9. The final LowGuard retains the actual R carries; they are not replaced by free bounded scalars. This is a uniform whole-central-corridor condition, not a fixed-column list.

These equations do not exclude the terminal return. No complete physical countermodel satisfying the full a-to-r-to-u-to-v-to-q-to-h-to-p-to-g history is claimed.

## Reflected inlet one

The other inlet is handled conditionally inside the conclusion. No inlet is added to the original caller.

If carry g(P-(j+1))=1, the reflected recurrence propagates through the existing zero-carry interval. For every j<i<returnIndex it forces

    g_i=9,
    carry g i=carry g(i+1)=0,
    carry g(P-i)=carry g(P-(i+1))=1.

The proof is an induction on the actual interval length. It does not assume that TwoTenAt repeats, and does not rename a changed ancestor phase.

The terminal-return clause would force the same inlet to zero, so this case has2*returnIndex<=W. If j+1<returnIndex, the preceding coefficient is9; the existing first_return_column theorem then bounds the return coefficient by14.

The immediate return returnIndex=j+1 is explicitly retained. The <=14 conclusion is guarded by the nonempty intervening interval; no missing previous-nine premise is inserted.

## Both true centers

Under inlet one, the actual width bound makes a centered return strictly later than j+1. The first-return bound10<=g_r<=14 then combines with the exact physical center:

* P=2*r+1: the central g coefficient is even, so g_r is10,12,or14. Symmetry gives g_(r+1)=g_(r-1)=9.
* P=2*r+2: the two central g coefficients agree. The existing next_return_alternatives theorem applies to that SAME next column. Its high/high sum restriction leaves g_r in10,11,14 and g_(r+1)=g_r.

The value11 is retained in the even-width center-pair case. No even-center exclusion is claimed. The complete next-column guard and post-return data remain available through RetainedPostReturn.

## Exact remaining obligation

Both k=4 and k=5 remain open, as does the distinct long a6=r6=9 arm in the parent.

This increment removes the penultimate return and any nonterminal return beyond the center. It further shows that a terminal return must have inlet zero and the whole central adjacent-sum restriction above. An inlet-one return is in the first half and, except for an immediate return, has coefficient at most14.

The unresolved physical join is whether the SAME retained a/r/u/v ancestry and its true weighted boundary carries permit the inlet-zero terminal corridor, or an inlet-zero interior return with a later reflected transition. The present proof does not evaluate that ancestral transport against the new central corridor. Bounds on independent copies of the carries would not answer this question.

The retained a14-specific k=5 conclusion h8=p8=9,g8=0 is unchanged. The current packet does not add unproved k=4 coefficient lower bounds. A prior single mirrored-word diagnostic failed SourceGuard; it is not a compatibility witness and supplies no branch exclusion.

## Audit and custody

New public inventory:12 full declarations,99 ordered inputs,4 full predicate-body Iff checks.
Additional imported inventory:6 declarations,36 ordered inputs,1 full predicate-body check.
The complete original172/1272/95 audit is retained. Whole inventory:190 declarations,1407 ordered inputs,100 body checks.

The inherited API correction68a087 binds the selected shifted-parent API712adba. Historical5730 and every old source/audit remain preserved. All new theorem statements, all private helper headers, exact creation/deletion inverses, the literal old-result join, and all source-only qualifications are in the packet. Axiom queries are supplied, not executed.
