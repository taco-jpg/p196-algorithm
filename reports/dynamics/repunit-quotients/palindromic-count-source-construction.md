# The full palindromic-count X07 source construction

**LEAN-VERIFIED · decimal reverse-and-add · arbitrary finite palindromic count lists.**

This package completes the input parametrization in
[AgentY13X07Renewal](repunit-quotient-eleven-step-exponent-doubling.md), Section 2, and connects the entire
family to the actual return and predecessor theorems. The earlier
[PaperX07Renewal](eleven-addition-doubling-formalization.md) already proved every carry transition for
arbitrary X/Y block strings and the headline existence result for every even
exponent at least 42. Its concrete sources used the sufficient subclass of
`u` zeroes, then `v`, then `u` zeroes. The present construction allows every
nonempty palindromic list, with no restriction on its length or entries.

## Exact construction

Let `counts=[a1,...,ab]` be a nonempty palindromic list of natural numbers and
put `h=6+8*b+6*sum(counts)`. Digits and coefficient words are stored from least
to most significant. The literal signed words are

`D=[7,-5,-2]`, `E=[0,-6,-9,9,6,0]`,
`B(a)=[7] ++ E^(a+1) ++ [-7]`, and
`r=D ++ B(a1) ++ ... ++ B(ab) ++ [2,5,-7]`.

`signed_word_antisymmetric` proves `reverse(r)=map(-·,r)`. The initial digits
are exactly `map(Int.toNat,r)`, which is the positive part of each signed
entry. Their sum is `s=14+22*b+15*sum(counts)`.

The required total mirrored adjustment is

`c=(6+7*b+6*sum(counts))%9`.

`adjustment_least_residue` proves that this equals the least nonnegative
residue of the paper's integer expression `5*(8-s)` modulo nine, including
when `8-s` is negative. Set `a=min(c,4)` and `b'=c-a`; both are at most four,
so they fit the paper's pair capacities four and seven. The actual block is

`A=[7,a,b'] ++ digitBlock(a1) ++ ... ++ digitBlock(ab) ++ [2+b',5+a,0]`,

where `digitBlock(v)=[7] ++ [0,0,0,9,6,0]^(v+1) ++ [0]`.

The two adjustments preserve every signed digit difference. The digit sum
is eight modulo nine; the block has length `h`, low digit seven and high
digit zero. With `q=10^h-val(A)`, the source has the canonical digit list
`A ++ map(9-·,A)` and value `(10^h-1)*q`. Its quotient has actual length `h`,
is positive and below `10^h`, and is two modulo nine.

## Source and row semantics

`countBlocks` translates the list to `X^a1 Y X^a2 ... Y X^ab`. The grammar
proof establishes both its exact width and the literal identity between the
coefficient half from the digit construction and row zero of the frozen
carry table. This translation inserts a separator only between consecutive
entries, so singleton lists and zero counts have the correct meaning.

`source_pairword` computes the pair word of the actual canonical source
digits. The first sum is consequently the value of row zero. Its normalized
value is at least `10^(2*h)`, so the first addition genuinely exits the old
guard. The actual mirror difference `R_h(A)-A` is strictly positive.

The existing arbitrary-word transition theorem then gives ten further
ordinary additions. Counting the first exit addition, the endpoint is

`orbit(source,11)=17039*(10^(2*h)-1)`.

Every term at indices zero through eleven is nonpalindromic. The terminal
quotient is guarded at exponent `2*h`. There is no supplied orbit equality,
carry pattern or source-realization assumption in
`guarded_palindromic_doubling`; its only premises are that `counts` is
nonempty and palindromic.

## Every other realization has the same first sum

The extension also formalizes the last sentence of the paper's source
construction. Let `A` be any bounded decimal digit list whose actual signed
differences equal `r`. The list is not required to be the chosen
residue-adjusted representative. The proof derives its length from the
signed-word equality and proves that its full complementary word is
canonical. In particular, canonicality is not an additional hypothesis.

Subtracting nine from the coefficient half converts it exactly to the
signed differences. Injectivity of that conversion gives the same entire
pair word. `realization_first_sum` therefore proves equality of the actual
first sums of the repunit products. The eleven-addition identity and all
nonpalindromic terms follow for every bounded realization. These numeric
claims do not even require a charge assumption; when the realization also
satisfies the guard, it is a source of the precise family considered in the
paper.

## Whole-family predecessor and nonrestart conclusions

`outer_literal` connects the four signed pairs of a bounded digit list to
the numeric low and high four-digit blocks used by
[PaperX07Predecessors](actual-predecessor-restrictions.md). For every guarded realization,
its actual quotient length and complement are recovered first. The prefix
is then exactly `(7,-5,-2,7)`.

`FamilySource(q)` explicitly means that `q` comes from some nonempty
palindromic count list and some bounded realization of its literal signed
word, with the actual guard. It includes the constructed representative and
all other guarded realizations. The proved prefix gives the following
consequences from the frozen symbolic predecessor theorem:

| Source claim | Endpoint | Exact meaning |
|---|---|---|
| At most one previous guarded step | `family_source_history_bound` | A positive charge-two quotient history that reaches any `FamilySource` has length at most one. |
| Preceding-return restriction | `preceding_family_return_bound` | An actual return from exponent `h` to `k` in `t` additions, followed by a guarded run ending at such an exit, has `2*(k-h)<=t+1`. |
| Shortest-return output cannot restart doubling | `three_return_no_family_source` | After every actual nonpalindromic three-addition return, the last guarded input four steps later is outside the entire family. |
| Doubled output cannot restart doubling | `doubling_output_no_family_source` | At every new exponent at least 28, its actual next exit lies outside the entire family. |
| Actual initial source through the next exit | `realization_nonrestart`, `palindromic_source_nonrestart` | Eleven ordinary additions are followed by a proved genuine next exit after at least 23 guarded steps; its last guarded input is outside the family. If that exit's first sum is nonpalindromic, it cannot return to any larger guarded exponent in three additions. |

The last theorem proves existence of the next exit and identifies the
ordinary integer at time `11+c`. It does not assume a future guarded run.
If that exit instead reaches a palindrome, a palindrome-free return
mechanism has already stopped.

## Proof map and validation

The nine registered modules separate grammar, digit pairing, charge and
source realization, literal signed words, ordinary dynamics, alternative
realizations, explicit source prefixes, general literal prefixes, and the
family-wide conclusions. The registry lists 30 exact public endpoints and
uses `P196.Dynamics.RepunitQuotients.PalindromicSources.Main` as its root. The root builds under
Lean 4.19.0 with Std-only repository dependencies. All printed public axiom
reports use only `propext`, `Classical.choice`, and `Quot.sound`; no unchecked
evaluation supplies a semantic bridge. Independent read-only semantic review
checked the arbitrary-list source, alternative realizations, literal prefix
bridge and complete next-exit statement against the paper, with no mismatch
found. Official registry verification and
independent kernel replay are performed by the integration task.

Together with the already registered renewal, rigidity, second-divisor,
next-exit and predecessor packages, this closes the previously recorded
arbitrary-palindromic-list source gap in the repaired Y13 reports. It does
not exclude different eleven-addition families, later unguarded returns or
other return lengths, and it does not prove indefinite renewal or decimal
Lychrel existence.
