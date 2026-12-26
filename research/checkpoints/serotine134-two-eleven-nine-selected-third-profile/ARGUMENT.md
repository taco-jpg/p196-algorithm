# Complete selected TwoElevenNine third-column profile

## Result and scope

The new module `P196.Actual196NongrowthAdjacency.TwoElevenNineSelectedThirdProfile` exports one theorem,
`two_incoming_two_eleven_nine_selected_third_profile`. It consumes the same twelve arguments as the unchanged
third-column refinement at `49e3af4d6f4a6eb9e9e7f3b7a8574e62f1109f28`.
It selects the zero-bit alternative by applying the separate public wrap
obstruction at `8be5c197458bb7666013f15aad2d3f9cd61e4b56`.

The conclusion retains the complete surviving profile, including
`6 ≤ V`, `7 ≤ Q`, `V+1 = Q`, both next-width identities, the complete
supplied column join, both admissibility facts, the three q arrays, the three
v bits and arrays, and the boundary relation `V = 6 → h = c`.
It additionally states the selected actual carry directly:
`carry q 3 = 0`.

This is a generic statement about the supplied functions v and q. It does not
select another canonical predecessor, attach a new actual-history premise,
or replace R126's separate history adapter. It does not assert occurrence
or exclude every history emitting the prefix [2,11,9].

## Unchanged callers

The caller order is exactly:

```text
v q V Q hv hq hVQ hvq hW h0 h1 h2
```

The inputs supply admissibility of v and q; `nextWidth v V = Q); equality
of every column below Q between `nextColumns v V` and q; the original
output-width premise `4 ≤ nextWidth q Q`; and the three emitted values
2, 11, 9. No V>=6 or Q>=7 premise is added. Those bounds are obtained from
the imported refinement and preserved in the result.

The literal source and audit type are byte-identical. The raw type is
940 bytes and the trimmed type is 934 bytes. The complete raw maps and
ordered arguments are in API_BINDINGS.json, not merely endpoint names.

## Public applications

The refinement receives all twelve original arguments in their original
order. Its result supplies the eight common facts, the actual q carry bit b,
the q prefix and carry arrays, and the complete disjunction of the b=0 and
b=1 alternatives. No private provider declaration is copied.

In the zero-bit alternative, the fourth coordinate of the q low-carry array
gives `carry q 3 = b`. Composing this equality with `b = 0` gives the
explicit selected actual carry. Rewriting only b=0 in the q prefix and low
array yields [1,5,9] and [0,0,0,0]. The reflected array and all surviving
existential data are returned unchanged.

In the one-bit alternative, the exact returned arrays give:

- `carry v V = 1`;
- `v 2 = 9`;
- `carry v 3 = 0`;
- `carry v (V-3) = 1`;
- `carry q (Q-3) = 1`.

These are ordinary coordinate projections from the imported equalities.
The branch also supplies `7 ≤ V`, which discharges the wrapper's
`2 < V` guard. The additive width equality and the complete v-to-q join
come from the common result of the same refinement application.

The public wrap obstruction receives those exact v, q, V, Q and derived
premises. Its conclusion is False. False elimination closes only this
proof branch. The consumer does not duplicate the accepted growing-nine
boundary proof or Foundation's public carry transport proof.

The distinction between the width facts is explicit: the original input
`hVQ` has type `nextWidth v V = Q`, while the wrapper receives
`hwidth : V+1 = Q`. The wrapper's complete join is `hjoin` on the same
functions, not a pointwise claim on only the displayed prefix.

## Complete surviving-field transport

The following nineteen predicates are preserved or directly specialized.
The existential witnesses a, c and h are the witnesses supplied by the
zero-bit branch.

| Field | Exact output | Transport |
|---|---|---|
| admissible_v | `Admissible V v` | unchanged |
| admissible_q | `Admissible Q q` | unchanged |
| width_v | `6 ≤ V` | unchanged derived bound |
| width_q | `7 ≤ Q` | unchanged derived bound |
| width_join | `V+1 = Q` | unchanged |
| next_width | `nextWidth v V = Q` | unchanged |
| complete_column_join | `(∀ i, i < Q → nextColumns v V i = q i)` | unchanged complete join |
| nongrowing_q_width | `nextWidth q Q = Q` | unchanged |
| selected_actual_carry | `carry q 3 = 0` | fourth list coordinate and b=0 |
| q_prefix | `[q 0,q 1,q 2] = [1,5,9]` | rewrite b=0, 5*0=0, 9+0=9 |
| q_low | `[carry q 0,carry q 1,carry q 2,carry q 3] = [0,0,0,0]` | rewrite b=0 |
| q_reflected | `[carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3)] = [0,0,1,1]` | unchanged |
| a_bit | `a ≤ 1` | unchanged b=0 witness |
| c_bit | `c ≤ 1` | unchanged b=0 witness |
| h_bit | `h ≤ 1` | unchanged b=0 witness |
| v_prefix | `[v 0,v 1,v 2] = [10,4+9*a,5+9*c]` | unchanged b=0 witness |
| v_low | `[carry v 0,carry v 1,carry v 2,carry v 3] = [0,1,a,c]` | unchanged b=0 witness |
| v_reflected | `[carry v V,carry v (V-1),carry v (V-2),carry v (V-3)] = [1,a,c,h]` | unchanged b=0 witness |
| v_six_corner | `(V = 6 → h = c)` | unchanged SAME-cut corner |

FIELD_TRANSPORT.json records each exact provider expression and the Lean
term used to return it. PUBLIC_APPLICATIONS.json records both full calls
and all six coordinate projections. TYPE_SELECTION_DELTA.json preserves
the complete old and new raw types with a reversible tail replacement.
That type comparison describes a new theorem; it does not edit the
original provider's full disjunctive statement.

The entire zero-bit existential tail matches the provider after whitespace
normalization. In particular, neither the last reflected carry h nor the
V=6 equality is discarded.

## Dependency and authorship status

R134 authored both source providers and this consumer. Root supplied the
genuine independent reviews. The current review of the refinement is
`610068160e2430b328165cbe08b7c723686c3787`; the current review of the wrap
obstruction is `2ecfc05cbb7327f9a1b5973da07e612fdb6b4597`. Both actual
reports were read and their content hashes, full source/API maps and paired
origins were authenticated for this packet. Their native-format updates
were documentary corrections; the source statements and proofs were
unchanged.

Both direct providers remain native pending in this preparation. The
consumer imports the refinement and therefore retains its transitive
ZeroGapTwoElevenIncomingClock custody boundary. The clock's historical
acceptance is recorded in saved Original239 text, but a portable original
object locator remains unresolved. Root owns that custody request.
No new original acquisition or rebuild is proposed here.

The wrap provider's GrowingNineUpperCutBoundary dependency is already an
accepted original object in the existing old-six closure. Its use does
not create a new intake requirement. This distinction does not make the
current consumer native accepted.

The consumer is outside the separate SIX/full10 native selection.
It changes no frozen source, gate, archival preparation, intake state
or ref. R126's actual-history composition remains separately owned.

## Static verification and publication

The author checker authenticates complete source and audit pins, exact
caller and type maps, both current independent reports, the nineteen-field
transport, six list projections, both direct public applications and the
full type-selection inverse. It records 147 static passes and zero
failures. Its portable reproducer repeats only these text/structure checks.

There are no new scalar proofs or enumerations, accepted proof executions,
native commands, original endpoints, binary reads, production validators,
intakes or ref actions. A single local audit-template spacing issue was
corrected before pairing and is retained in AUTHOR_DRAFT_LAYOUT_NOTE.json.
The paired source was unchanged.

Publication encountered a transient create-commit tree-availability error
and subsequent immutable source-read 404 responses. The tree and commit
were later authenticated through their actual metadata, and both full
source files plus the exact two-addition comparison passed. The receipt
preserves these service observations without treating them as Lean results.

Independent review and native checking of this new theorem remain pending.
