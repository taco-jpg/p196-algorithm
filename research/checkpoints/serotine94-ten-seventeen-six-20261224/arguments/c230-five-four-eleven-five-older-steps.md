# Five incoming steps exclude the exact prefix [5,4,11]

Status: source-only. Independent source review and native compilation are pending.

## Public boundary

The full7 endpoint `physical_five_four_eleven_incoming` takes the same
source p and target, their two widths, source admissibility, one physical
map, and the target prefix [5,4,11]. It returns all three caller propositions
unchanged, followed by a complete necessary disjunction. Each branch records
source width at least four, the exact width relation, the total carry,
the predecessor prefix, and all first-three low and reflected carry ports.
The final reflected carry in the growing branch is retained as a bounded
free bit.

The full23 endpoint `physical_five_older_steps_no_five_four_eleven`
takes six row functions j,k,l,m,n,o, six widths, five source admissibilities,
five maps k→j, l→k, m→l, n→m, o→n, and Prefix j LJ 5 4 11. Its result is False.
No canonical row, orbit membership, clock, or additional older edge is
selected or inferred.

## Exact immediate alternatives

The source of [5,4,11] must be one of these two necessary alternatives:

| Mode | Source prefix | Low carries 1,2,3 | Reflected carries L−1,L−2,L−3 | Width |
|---|---|---|---|---|
| Nongrowing | [2,12,5] | [0,1,0] | [1,0,0] | N=L |
| Growing | [14,9,1] | [1,1,0] | [0,0,H], H≤1 | N=L+1 |

This is a necessary cover, not a claim that either row occurs in the actual
196 orbit or that every displayed carry profile is globally realizable.

For nongrowth, the proof uses a small Cell record with coefficient and bit
bounds, both exact carry quotients, and the subtraction-free equation

Y + 10(K + high) = 2X + low + H.

The cell is obtained from the same physical map and accepted carry laws.
The odd/zero, even/high-one, even/low-one, eleven/low-one, and one/high-one
scalar lemmas isolate each one-column calculation from source index aliases.

The head-five nongrowing cell gives X=2 and first ports [0,1]. Its second
cell gives X=12 and ports [1,0]. Its third gives X=5 and ports [0,0].

For growth, the accepted outer equation and high quotient give source head
14 and low carry one. The second equation is
4 + 10K = M + 5 + H with H=(M+J)/10 and K=(M+1)/10.
The coefficient and bit bounds force M=9,H=0,J=0,K=1.
The third emission then reads 11=(X+1)%10+9, while its high quotient is zero.
Hence X=1 and low carry three is zero. Its reflected inlet stays free
within its existing bit bound.

## Nongrowing branch and the accepted first leaf

For target [2,12,5], growth would have head two and second at most eleven
by the accepted `overflow_outer_two_second_le_eleven` theorem. Its second
coefficient twelve therefore forces nongrowth.

Two calls to accepted `even_no_overflow_inverse` yield source coefficients
one and six with both corresponding inlet pairs zero. The third odd cell
gives coefficient two, low carry zero, and reflected carry one. Thus the
same next row is [1,6,2].

The supplied m→l map transports that prefix into the exact output of m.
The final contradiction is a direct call to the accepted full3 theorem
`DecimalPrefixObstruction.no_output_prefix_one_six_two`.
No new proof of that accepted exclusion is introduced.

This branch already closes after three incoming edges into j. The public
full23 caller still retains all five supplied maps uniformly, because the
other branch needs them.

## Growing branch and the accepted second leaf

The remaining exact same-row chain is

- [5,4,11] has growing predecessor [14,9,1];
- [14,9,1] has nongrowing predecessor [7,4,10];
- [7,4,10] has nongrowing predecessor [3,12,4];
- [3,12,4] has nongrowing predecessor [1,16,1].

Growth cannot emit head fourteen: the accepted outer equation and the
source coefficient bound contradict its low quotient. The first
nongrowing column of [14,9,1] uses accepted even inversion; the remaining
two cell calculations retain low ports [0,0,1] and high ports [0,1,1].

For [7,4,10], a growing source would have head sixteen. Its exact second
equation implies 7 ≤ target 1 + 1, contradicting target second four.
The nongrowing cells then give [3,12,4] with low [0,1,0] and high [1,0,1].

For [3,12,4], growth would have source head twelve. Its second equation
forces source second eighteen and the adjacent reflected carry one.
The reflected contribution to the third output is consequently at least
eight, contradicting target third four. The nongrowing cells give
[1,16,1], with low [0,1,0] and high [1,0,1].

The last supplied map o→n emits exactly [1,16,1]. The accepted public
`IncomingPredecessorPrefix.output_outer_one_next_bound` gives
16 ≤ 1+2, a contradiction. This exact accepted general inequality was
located in the authenticated 92-source corpus before publication.
The preliminary new inequality draft was stopped and never published.

## Widths and indexing

Every first-three classifier derives source width at least four from
`input_width_ge_four`, using the actual emitted target prefix and its
unequal outer/third and second/third coefficients. All map reads are
performed only at fitted target indices. Nongrowth fixes the two widths
equal; growth fixes target width to source width plus one.

The identities L−1−1=L−2, L−1−2=L−3, and L−1+1=L are established by
omega before use. No disjoint-end or minimum-center assumption is added.
The local equations remain valid when fitted left and right positions alias.

## Reuse, source provenance, and import custody

Two private plain-Nat helpers are copied literally from the reviewed
SixteenTenZeroFiveOlderSteps source f8c6fcb3. The construction records their
whole exact text and offsets in both sources. Their existing generic57
source review is separate; the copied helpers create no new accepted-object
or native credit. All physical calls use accepted public Foundation,
PrefixObstruction, and PhysicalTransport interfaces.

The new module directly imports IncomingPredecessorPrefix and
PhysicalTransport. Its exact import closure has five project source nodes
and five project edges, with Std as the external Foundation dependency.
The Foundation, PrefixObstruction, and PhysicalTransport records are
already in the selected 229-original restore set and remain unchanged.

IncomingPredecessorPrefix is a separate historically accepted canonical
original. The complete saved ordinary custody lookup 5c5a69b4 binds its
source da4e44e0, original run51660194844/job159687262243, source commit
a082a256, evidence37e93912, accepted key ca4741a4, original object member,
full unprojected canonical report, imported audit, and archive metadata.
It is not selected into the current 229-object restore set by this packet.
Any later restore selection must retain the original canonical schema,
full report, archive and Lake companion identities. No archive or object
payload was acquired, and no accepted proof was rebuilt or replayed.

The full7 and full23 audits contain the exact source types and all thirty
ordered explicit inputs. Construction checks and source reasoning are
author checks; they do not imply independent review, successful Lean
elaboration, strict native acceptance, or an actual196 occurrence.

## Upstream scope correction

Root's separate predecessor refinement for [10,9,2+B] retains both
nongrowing [5,4,11] and growing [9,9,12+B] possibilities. This module applies
only after the exact [5,4,11] target and its five older edges are supplied.
It does not eliminate that distinct growing sibling. Root owns the
immediate inverse into i and the actual-history attachment.
