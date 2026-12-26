# Actual196 A0: the arbitrary gap forces a fourteen return

Status: source-only; strict Lean compilation, replay, imported-axiom audit 和 admission remain pending.

Source: P196.Actual196AZeroNineRun
Git blob: a58b27b4adce88647e7bd11d784dc94ea4a87afa
SHA256: be519bb56a2a3a6e0dc8de3c1d150dfe60a1dc1ca084b46adc4fa0cc701f0e94
Bytes: 32740

## Result

Let d be the canonical decimal digits of the actual orbit value at time t, with t >= 104, m >= 1 和 width L >= 2m+9. Suppose its folded prefix is the existing nonfull A0 target ZeroGapA.target m 0.

The SAME ordinary second predecessor f at time t-2 has width L-1, overflow carry 1 和 folded prefix

    14,14,0^(m+1),14,14.

This return restriction holds for every permitted L. It is not restricted to the minimum-width centre case.

When L <= 2m+11, that all-even prefix together with its reflection covers f completely. The existing actual-positive-image AllEven/high-head theorem then makes orbit196(t-2) a palindrome. Under the explicit hypothesis that no orbit value through time t is palindromic, the remaining A0 width therefore satisfies

    L >= 2m+12.

This leaves larger A0 interiors, B 和 the separate nongrowth first-hit alternative open.

## Actual witnesses are retained

The source keeps canonical witnesses d,e,f,g,h at times t,t-1,t-2,t-3,t-4. Their widths are

    L, L, L-1, L-1, L-2,

with the e/f/g/h carry clock 0/1/0/1. The public endpoints retain the complete forward-column identities E -> D, F -> E, G -> F 和 H -> G. No spatial factor is promoted to an ordinary orbit value.

The already established inverse census gives four possible returns for f:

| f return | Same nongrowth predecessor g return |
|---|---|
| 5,5 | 2,12 |
| 5,14 | 2,17 |
| 14,5 | 7,2 |
| 14,14 | 7,7 |

Before that return, the actual even-prefix equations force g to have 7,7 followed by m+1 zeros, with both physical carry ports zero. Its same older predecessor h must overflow, by the old actual-sevens result. The first three overflow equations give either 16,0,0 or the nine branch. The existing actual196 W3 certificate excludes the first branch; it is not regenerated.

Induction on the genuine low/high carry equations therefore gives h the prefix 16 followed by m+2 nines, with the relevant low 和 high carries all 1. This is a uniform induction in m, not a list of fixed-depth examples.

## The return contradiction uses the physical delayed digit

At the first return after h's nine run, g's emitted coefficient x is 2 or 7. The same carries force h's coefficient there to be x+9: respectively 11 or 16.

The next reverse digit is fixed by the physical relation

    delayed = (h_i + highCarry) % 10.

Since the high carry is binary, a source coefficient 11 makes the next emitted folded coefficient at most 11. This rules out the g returns 2,12 和 2,17. A source coefficient 16 makes that next emission at least 6, ruling out 7,2. Only 7,7 survives, so f's returned pair is 14,14.

The source uses folded_emission_overflow 和 folded_delay_update on the SAME h, not an unconstrained delayed variable or independently chosen local transition.

## Relation to AZeroMinimum

| Earlier endpoint | Relation |
|---|---|
| actual_A0_minimum_predecessor_palindrome | The new small-interior endpoint specializes at L=2m+9 with identical t,m hypotheses 和 canonical f. The two middleRow definitions unfold to the same list. |
| first_hit_A0_minimum_impossible | The new bound L>=2m+12 contradicts the old L=2m+9 case under the same first-hit premise. |
| actual_middle_five_impossible | Retained as an older result with broader positive-time hypotheses. No global subsumption is claimed. |

The new file does not copy the old centre_five_impossible proof. Seven small extraction/port helpers are reused exactly 和 individually hash-bound. The final all-even coverage uses elementary list membership 和 reflection after the newly forced uniform return.

The old author audit's overlong middleRow definition-header record is preserved historically. This source audit bounds each definition/theorem at its own assignment delimiter; the old Lean source itself was unchanged.

## Existing-result attribution

The eleven inverse families, the A0 first predecessor, the [14,14,9] exclusion, the actual-sevens overflow implication, the actual W3 forward certificate 和 the actual AllEven/high-head palindrome theorem are existing accepted-source results. The new contribution is their correlated composition through the arbitrary zero/nine run 和 the physical delayed-digit return obstruction.

The existing AOddSourceHistory [16,9,13] branch remains separate. This note claims no new inverse census, forward closure, orbit enumeration or complete first-hit classification.

## Source review boundary

The author audit binds 35 defining API excerpts to 17 exact source bodies, 28 declaration headers, four public prints, seven exact reused private helpers 和 the unchanged 136-module / 226-edge closure. It also records 164 bounded scalar satisfying assignments across five families. These are author data/scalar checks, not Lean verification or an independent source review.

The original 130-pair archive recovery is unchanged. Its separately observed result changes the next recovery design, not this mathematical source's theorem statements. ALate remains tied to its original source/object authority. No accepted proof is rebuilt.

## Remaining mathematical frontier

For L >= 2m+12, reflection no longer makes the currently constrained prefix cover the whole second predecessor. The source does not constrain that entire central interior. Any further contradiction must keep these same actual canonical predecessors 和 their carries, or prove another valid temporal implication. The B 和 nongrowth alternatives remain explicit.

Artifacts:
- Source a58b27b4adce88647e7bd11d784dc94ea4a87afa
- Author audit b8284b6c9dacd5fa7f85a354a357d68a65319e4a
- Provenance 0ec7edb9ea7ec9b226d7f9ec9eedf3fddf90a477
- Existing minimum Root review 6a33acfb6c3ef6bb2b2130367042491a4bc7d105
