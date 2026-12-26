# Actual A0: alternating fourth-predecessor ports before the earliest carry rise

Status: source-only. No Lean compilation, checker replay or object admission is claimed.

## New statement

The current source preserves the same canonical witnesses of the decimal196 orbit at times \(t-1,t-2,t-3,t-4\). Put \(N=L-1\), \(p=\operatorname{columnSum}(f,N)\), \(q=\operatorname{columnSum}(g,N)\), \(r=\operatorname{columnSum}(h,N-1)\). The earlier result locates the first odd coefficient of \(p\) at \(i\), with \(p_i=9\), \(q_i=4\), actual digits \(f_i=4\), \(f_{N-1-i}=5\), and an eventual low-carry rise in the same \(q\).

This successor selects the *earliest* such rise, at \(j+1\). For every \(i+s<j\),

\[
r_{i+s}-9\,\operatorname{carry}_r(i+s+1)=4+(s\bmod2),
\]

and

\[
\operatorname{carry}_r(i+s+1)
=\operatorname{carry}_r(N-1-(i+s)).
\]

The actual coefficients therefore alternate between the choices \(4/13\) and \(5/14\), with the matching carry0 or carry1. For \(0<s\) before the rise, both actual folded coefficients satisfy \(q_{i+s}=p_{i+s}=9\). This is a uniform interval theorem, not a bounded list of examples.

At the first rise, the previous alternatives reduce to

| \(q_j\) | \(p_j\) | Current conclusion |
|---:|---:|---|
|10|0|Survives|
|12|5|Survives|
|14|9|Survives only at even distance \(j-i\), with \(r_j=9\) and ports0/0, or \(r_j=18\) and ports1/1|
|17|14|Excluded by the actual fourth-predecessor balance|

## Why the actual row matters

The output equation is the overflow equation of the same canonical fourth predecessor:

\[
q_k+10(c_{k+1}+c_{N-k})
=r_k+r_{k-1}+c_k+c_{N-1-k}.
\]

Its indices use width \(N-1\). The reflected quotient contains the shifted previous coefficient \(r_{k-1}\). Replacing it with an unrelated local predecessor would remove the constraint used here.

The new public interface in FirstOddNine derives \(r_i=4\) with ports0/0 or \(r_i=13\) with ports1/1 from the actual whole-word grammar walk. The relevant edge is fall→quiet. Each subsequent holding column has output9; the quotient equations propagate the alternating normalized coefficient. At the first rise, these same equations give \(q_j\le15\), eliminating17.

For output14, a remaining local possibility would have \(r_j=9\) with mixed ports0/1. The existing SkewNine theorem excludes this using the entire reflected row and the two actual \(q\) ports1/1. The surviving14 alternatives have even distance from \(i\).

## Exact reuse and novelty

The previous FirstOddNine source remains byte-for-byte intact inside a single additive interface successor. Two declarations and one printed endpoint are inserted; no old theorem statement or proof is rewritten.

The finite-minimum induction is copied exactly from Actual196AZeroInterior. The word-agreement induction is copied exactly from FirstOddNine. They are proof scaffolding, not additional novelty claims.

The new content is the same-witness unbounded holding interval, the exclusion of the17 onset, and the parity/port restriction on14. The old lower width \(L\ge2m+14\), source prefix and first-hit hypotheses are retained rather than re-proved as new results.

## Remaining obstruction

The theorem still assumes the actual A0 prefix, \(t\ge104\), \(m\ge1\), and a first palindrome at \(t+1\). The10/12/14 onset cases are not eliminated. It does not establish that every hypothetical decimal196 palindrome enters this A0 branch, resolve the separate B branch, or prove decimal196 nonpalindromicity.

The pending source closure has144 modules:136 historical accepted dependencies, the admitted original Image and Blocks pairs, and six sources still requiring strict verification. Earlier121 is not imported. The current A0 fix01 gate stays frozen.

A prior FirstOddNine author-prose typo is explicitly corrected here: output head7 gives predecessor head6 or16; the existing source correctly excludes6 and selects16. Root80 records the correction without changing that source.

## Verification boundary

The author audit checks486 source/metadata facts,32 exact API excerpts from10 defining bodies, all dependency edges, and the one-insertion forward/reverse delta. Six scalar families cover912 assignments. The Lean source contains the interval induction and actual-orbit wrapper; those proofs remain strict pending. The author audit is not an independent source review.
