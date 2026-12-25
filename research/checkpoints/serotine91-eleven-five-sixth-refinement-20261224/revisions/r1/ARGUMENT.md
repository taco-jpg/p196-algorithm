# R5 structural proof isolation

## Observed outcome and scope

The original candidate was `73390e55d3f5fdca03656acef297503392e0d163`.
Its actual evidence carrier was `ac9bff28b0f6e2e698234540be97dd9880672cfa`,
run `51813865342`, job `160184868184`. Compilation exited with code 124
after 1200.0115202499999 seconds. The compile log contains zero bytes.
No declaration, tactic, line, or expression can be identified as the cause
from that log. There was no resulting object, replay, or type/axiom audit.
The original remains one attempted native stage and zero accepted modules.

This revision is a structural optimization of the existing proofs. It does
not claim a measured speedup or a verified compile result. Both public
theorem signatures, the complete 55-clause actual history, the selected
canonical witnesses, both final proof tuples, and the full expanded audit
are unchanged. The two accepted project imports, source options, resource
caps, runtime, and native guard are unchanged. No new inverse computation,
orbit evaluation, transition census, or finite-case data has been added.

All eleven original raw files are retained under `original_failure/`, with
their byte lengths, SHA256 values, and Git blob identities checked against
the original intake ledger. The empty compile log, its receipt, the failed
publication, both result files, and the frozen source/audit remain separate
from this uncompiled revision.

## Structural change

The old physical proof used `omega` 59 times while accumulating nine rows,
their admissibility and prefix facts, eight transition identities, and
numerous unrelated carry expressions. The actual wrapper used it another
16 times after introducing large imported histories. These counts describe
the source structure; they do not localize the observed timeout.

The new physical and actual public proofs contain no `omega` calls. They
call private lemmas whose parameters are only the relevant natural numbers
and scalar assumptions. Two existing private scalar signatures remain
exactly the same, but their bodies now compose these small lemmas. Eighteen
new private lemmas provide fixed-digit arithmetic, quotient ranges,
linearized emissions, three growth ranges, width room, time subtraction,
and the final scalar implication.

The following six earlier private declarations are byte-for-byte unchanged:
`next_agrees`, `five_coordinates`, `oldest_growth_scalar`,
`growth_sixth_identity`, `checked_oldest_fifth`, and
`checked_r5_high_quadruple`. The latter two still check the same imported
tables. There is no replacement of those tables and no new table lookup.

## Four nongrowth emissions

Write `x = g 5`, `y = j 5`, `z = c 5`, `w = b 5`, and `v = f 5`.
The four inner reflected carries `bg`, `bj`, `bc`, `bb` are bits.
The existing cut equations give

\[
10\le x+bg\le19,\qquad y+bj\le9,\qquad z+bc\le9,
\qquad10\le w+bb\le19.
\]

Because `x <= 18` and `bg <= 1`, the first cut also gives `x >= 9`.
The first emission is therefore the sum of two quantities in the decimal
band from 10 through 19. The next two emissions are sums of quantities in
the band from 0 through 9. Their exact linear forms are

\[
y+20=2x+1+bg,\qquad z=2y+bj,\qquad w=2z+bc.
\]

The revision derives each form in a separate three-variable private lemma.
The remaining joint lemma receives only these linear equations and bit
bounds. From the last cut, `w >= 9`. Then `w = 2*z+bc` gives `z >= 4`;
`z = 2*y+bj` gives `y >= 2`; and `z+bc <= 9` gives `y <= 4` and `z <= 9`.
The first linear equation forces `10 <= x <= 11`. Thus the original
conclusions `x = 10 or 11`, `y = 2 or 3 or 4`, and `4 <= z <= 9` follow.

If `x = 10`, the same linear equation and `y >= 2` force `y = 2`.
Consequently `z <= 5` and `w <= 11`. Together with `w >= 9` and its high
cut, the last emission has exact linear form

\[
v+20=2w+1+bb.
\]

It follows that `v <= 4`. This is the same conditional bound as in the
original proof. No new alternatives or bit assignments are enumerated.

## Three growth emissions

The existing physical equations have the form

\[
a=(v+1)\bmod10+6+\lfloor(v+bf)/10\rfloor,
\]
\[
e=(a+1)\bmod10+2+\lfloor(a+ba)/10\rfloor,
\]
\[
u=e\bmod10+3+\lfloor(e+be)/10\rfloor,
\]

where each displayed carry is a bit and `v <= 18`.

The first isolated lemma gives `6 <= a <= 16`. If `v <= 4`, its quotient
is zero and its remainder is `v+1`, so `a = v+7` and `7 <= a <= 11`.

For the second growth, the existing split `a <= 8` versus `a >= 9` is kept.
In the first branch `e = a+3`. In the second branch,
`e+7 = a + (a+ba)/10`. These give `2 <= e <= 11`. Under the stronger
`7 <= a <= 11`, they give the exact two intervals `10 <= e <= 11` or
`2 <= e <= 5`.

For the third growth, the existing splits are `e <= 8`, `e = 9`, and
`e >= 10`. They respectively give `u = e+3`, `u` equal to 12 or 13,
and `u+6 = e`. Hence `4 <= u <= 13`. The two stronger intervals above
give `u <= 8`. The public scalar wrapper composes these three results;
it contains no arithmetic automation of its own.

The already reviewed `oldest_growth_scalar` proof is unchanged. It still
gives `h 5` in `{4,5,13,14}`, with `{4,13}` when `g 5 = 10` and `{5,14}`
when `g 5 = 11`. A separate three-variable lemma combines `g 5` in
`{10,11}`, the existing `g 5 = 10` implication, and `u 5 >= 9` to conclude
`g 5 = 11` and `h 5` in `{5,14}`.

## Fixed-head physical identities

For a bit `b` and a fixed remainder `r` satisfying `r+1 < 10`, the new
`fixed_digit_band` lemma proves both

\[
\lfloor(10q+r+b)/10\rfloor=q,\qquad
(10q+r+b)\bmod10=r+b.
\]

This replaces broad-context arithmetic for the already fixed heads.
At index four, the original `next_column_no_overflow` identity and the
unchanged low carries reduce to the following exact equalities. The new
`fixed_column_sum` lemma uses additive cancellation only.

| Row | Reduced column identity | Resulting reflected carry at five |
| --- | --- | --- |
| `g` | `23+1 = 23+carry g (G-5)` | `1` |
| `j` | `8+0 = 8+carry j (G-5)` | `0` |
| `c` | `17+0 = 17+carry c (G-5)` | `0` |
| `b` | `35+1 = 35+carry b (G-5)` | `1` |

The delay remainders at the three growths are respectively `16+b`, `12+b`,
and `3+b` modulo ten. The same fixed-digit lemma yields `6+b`, `2+b`, and
`3+b`. Associativity alone then produces the original three displayed
growth equations. The subsequent calls to the original carry-transition
and emission APIs are unchanged apart from explicit room arguments.

All needed width room is proved once from the existing assumptions
`6 <= H`, `G = H+1`, `V = G+1`, `W = V+1`, and `L = W+1` in a private
five-number lemma. Two one-number subtraction identities normalize
`N-1-4` to `N-5` and `N-1-5` to `N-6`. This removes arithmetic automation
from every public physical width side condition without adding premises.

## Actual history and witness preservation

The actual wrapper still calls exactly the same accepted HighFifth,
LowFifth, OlderIncomingForks, and canonical-width interfaces. Both imported
table projections and their complete selected tuples are unchanged.

The internal age bound is isolated to three natural numbers: the existing
`L >= 13`, equality to the canonical width `N`, and `2*N <= t+7` imply
`t >= 19`. A one-variable lemma then supplies the same eight predecessor
time equalities, from `t-8+1 = t-7` through `t-1+1 = t`.

The width equalities between the supplied rows now use equality symmetry,
transitivity, and congruence directly. The two impossible prefix branches
use the same equalities to derive the closed contradictions `7 = 16` and
`6 = 8`. No row is reselected. All canonical transitions, all actual
coordinates and carries, and the complete final witness tuple remain the
same. The lower bound `6 <= H` passed to the physical theorem is obtained
directly from the existing `9 <= H` witness.

## Verification status and remaining gate

`build_revision.py` checks exact reversal of every recorded source edit,
both public signatures, the unchanged full audit regenerated from exact
owner metadata, both final tuples, all unchanged helpers/imports/options,
and every original failure byte and Git blob identity. `SOURCE.diff` and
`PROVENANCE_R1.json` record the concrete changes. `STATIC_CHECKS.json`
records source-level checks only.

No compiler, Lean process, replay, kernel/type audit, native executable,
remote request, or ref mutation was run while preparing this revision.
Independent source review is required before a same-scope controller
successor. Any later actual gate must keep the original resource caps and
must retain the original timeout as failed history. Only that original
gate can determine whether the structural revision compiles within the
existing limits and satisfies the unchanged full2 audit.
