# A canonical predecessor obstruction for the actual incoming-nine ancestry

Status: complete Lean source, not yet compiled or kernel accepted. Source module `P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix`, initial SHA-256 `f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6`. Six public endpoints. This argument does not resolve P196.

## Statement

Let a positive ordinary decimal integer have a positive reverse-and-add predecessor. Write its actual symmetric digit-pair coefficients as `Q`, with canonical width `N >= 3`. If `Q(0)=1`, then

\[
Q(1)\le Q(2)+2.
\]

Consequently none of `(1,6,1)`, `(1,7,2)`, `(1,7,3)` can begin the pair-coefficient word of any positive ordinary successor. More generally the same exclusion holds for `(1,b,c)` whenever `b >= 6` 和 `c <= 3`.

## Exact carry argument

Use the one actual source word `q`, its actual carries, 和 its actual output `Q = nextColumns q L`. The existing `DecimalPrefixObstruction.no_overflow_outer_ge_two` excludes a nongrowth transition immediately, because its output outer coefficient is at least two. Thus the transition grows, `N=L+1`, with `L>=2`.

The existing outer-emission formula, `0<q(0)<=18`, 和 `Q(0)=1` force `q(0)=10`. The first forward carry is therefore one. Put `x=q(1)` 和 `c=carry q (L-2)`. The actual bounds give `0<=x<=18` 和 `0<=c<=1`. The backwards transition 和 delayed-digit identities give

\[
Q(1)=((x+1)\bmod 10)+\left\lfloor\frac{x+c}{10}\right\rfloor,
\]

\[
Q(2)=\operatorname{extended}(q,L,2)+((x+c)\bmod 10).
\]

The second formula deliberately retains `extended q L 2`; it remains correct when `L=2`, where that position is the appended carry. No nonexistent interior digit or stronger width assumption is used.

Write `x+c=10k+r`, with `k<=1` 和 `0<=r<=9`. The first formula becomes `((r+1-c) mod 10)+k`, which is at most `r+2`. The second is at least `r`. Hence the claimed inequality follows. The Lean source derives these equations from the original folded-carry lemmas 和 closes the bounded natural-number arithmetic with `omega`.

## Canonical binding

The numeric wrappers do not select a convenient independent predecessor. `representation_next` constructs the digits of the actual successor of the supplied original canonical source. The existing `DecimalPrefixObstruction.canonical_columns_agree` identifies its full physical width 和 every physical coefficient with the caller's canonical successor. The inequality is transported through these exact equalities. The final endpoint applies to every positive seed at every time `t>=1`, using the original `orbit_add` 和 `orbit_positive`.

## Connection to the active P196 obligation

Researcher18's separately preserved `NongrowthPrefix` source classifies three consecutive same-width nongrowth inverses of an original prefix `10,{8,17},{1,10}`. Its only surviving earliest prefixes are exactly the three excluded above. The shared states 和 all nine local carry witnesses remain attached to the same three physical rows. Combining the two statements eliminates that ancestry once the earliest row itself has a positive predecessor. Its exact `0001000` adapter keeps the actual final palindrome at time `t+7`; the later two-nongrowth refinement can additionally reuse the already verified `overflow_outer_two_second_le_eleven`.

The missing work is actual native acceptance of these new sources, then their explicit composition with the remaining global first-palindrome cases. Neither source-only review nor this conditional composition establishes that every hypothetical first palindrome has the excluded history.

## Existing dependencies reused

Only `P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction` 和 `P196.Foundations.LychrelDigitSums` are imported. Their exact source hashes 和 original replay keys match the passed report at `92af573a93dc23479019fd189ca711318fb086a1`; `predecessor-prefix-dependency-intake.json` preserves that intake. No pending incoming-parity or full-path module is an import, 和 no accepted dependency was recompiled, replayed, or independently reproved while preparing this source.
