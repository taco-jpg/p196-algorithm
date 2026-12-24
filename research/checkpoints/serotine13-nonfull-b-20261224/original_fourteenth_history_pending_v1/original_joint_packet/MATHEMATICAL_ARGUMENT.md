# Original fourteenth history with retained terminal potentials

Status: complete Lean source with complete-type imported audit harnesses; native compilation, same-object replay, imported audits remain pending. This packet contains no new inverse query, W3 enumeration, physical transition census, or native execution.

## Mathematical result under the original sharp hypotheses

The joint theorem retains the same canonical original196 rows e11, e12, e13, e14 at times t-11 through t-14. The original hypotheses are t >= 113, m >= 4, the canonical width 2*m+9 B-prefix row at time t, its outgoing carry 1, plus a palindrome at time t+1. The conclusion keeps the three complete coefficient-word joins e14 -> e13 -> e12 -> e11, with all earlier original13 data.

There are three cases. Every prefix below is a coefficient prefix of the indicated same canonical row.

| Twelfth carry | Fourteenth head | Fourteenth width | Fourteenth carry | Time window |
| --- | --- | --- | --- | --- |
| 1 | 2 | 2*m+5 | 0 | 4*m+17 <= t <= 8*m+20 |
| 0 | 5 | 2*m+5 | 0 | 4*m+17 <= t <= 8*m+21 |
| 0 | 9 | 2*m+4 | 1 | 4*m+17 <= t <= 8*m+18 |

The first case retains exactly these three ordered (e13 image, e14 source) prefix pairs:

- ([5,14,3], [2,17,1])
- ([5,14,7], [2,17,3])
- ([5,14,8], [2,17,3])

These are allowed ordered pairs; they are not three separate biconditionals. The same source prefix [2,17,3] can occur with either of the two listed image prefixes. The excluded old image [5,14,2] had the sole old inverse prefix [2,17,0], which the independently prepared zero-prefix theorem rules out. This refinement reuses the four existing inverse rows without recalculating them.

The other two cases retain the complete existing thirty-pair relation from BDeltaOneFourteenthGrowthProfiles.sourceImagePairs. In particular, head 9 is classified as overflowing using the same image head 10; head 9 alone does not imply this carry. The source/image correlation is never replaced by independent membership conditions.

The universal corollary is 4*m+17 <= t <= 8*m+21.

## Retained terminal-potential argument

Let q_s be the coefficient word of the original canonical196 row at time s, with width W. The generic new endpoint keeps the terminal terms from the accepted one-step potential inequalities:

    s + 11 + lowerPotential(q_s(0)) <= 4*W
    2*W + outerPotential(q_s(0)) <= s + 7.

For the lower inequality, summing the accepted lower_potential_step inequality gives

    lowerPotential(q_s(0)) + s + 4*3
      <= lowerPotential(q_0(0)) + 4*W.

The seed head is 7, so its lowerPotential equals 1. This yields the displayed lower-potential bound. For the upper inequality, summing outer_potential_step gives

    outerPotential(q_s(0)) + s
      <= outerPotential(q_0(0)) + 2*N,

where N is the original number of nongrowth steps. The accepted identity W+N=3+s 和 outerPotential(7)=1 give the displayed upper-potential bound. These arguments retain the exact terminal terms discarded by the older public width wrappers.

The proof uses iterPairs_representation for the same original196 orbit. Canonical uniqueness transports both reflected digits to the supplied canonical row. The seed canonical witness is supplied locally only because the old canonical196 theorem is private; public digits196 和 all accepted one-step inequalities are reused.

At s=t-14, the terminal values are:

| Head | lowerPotential | outerPotential |
| --- | --- | --- |
| 2 | 3 | 0 |
| 5 | 2 | 0 |
| 9 | 1 | 2 |

Substitution into the two retained bounds gives exactly the three branch windows above. No asymptotic estimate or additional time hypothesis is used.

## Rejected naive width deduction

An initial suggestion was that the fourteenth width bound W <= 2*m+5 alone should imply t <= 8*m+21. This is false as a deduction from the old coarse bound. With s=t-14, the old inequality s+11 <= 4*W gives only t <= 8*m+23. The old thirteenth consumer already gave the stronger upper bound 8*m+22. Therefore the new upper bound 8*m+21 must be justified using retained terminal potentials, as the Lean source does.

The universal upper bound 8*m+21 is also obtainable from the already known thirteenth head classification after retaining terminal potentials. It should not be attributed solely to the additional fourteenth row. The new fourteenth history additionally supplies the exact three/30 prefix correlations, retains the complete same-row joins, excludes image [5,14,2] in the nongrowing13 branch, 和 gives the sharper upper bound 8*m+18 in the head9 branch.

## Verification boundary 和 dependencies

The original accepted potential definitions, one-step inequalities, width_count_identity, iterPairs_admissible, iterPairs_representation 和 canonical uniqueness are reused. Their original source is lean/P196/Foundations/LychrelDigitSums.lean at b22aec9e3fb24a372f956535e3ce1804ea1648ae, Git blob 8a865176625283648a8a20dd2411ed77670eb0a2. The exact excerpt is preserved beside this note.

Research dependencies remain subject to their own genuine hosted acceptance records. This source checkpoint does not promote a reviewed or pending dependency to accepted status. The fourteenth branch classifications, zero-prefix exclusion, current thirteenth history 和 this packet must all be supplied with accepted objects before the final consumer can be recorded as checked.

Every new public theorem has a complete-type imported example plus an exact #print axioms command. There is no claim that these harnesses have run. Source review does not establish compilation. No P196 proof or disproof is claimed here.
