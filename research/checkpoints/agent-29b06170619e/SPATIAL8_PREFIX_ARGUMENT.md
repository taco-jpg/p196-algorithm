# Exact finite-prefix route for spatial-eight B

## Scope 和 status

The fixed original-clock profile is `[15,5,3,17,14,12,16,14]`, from the
historical band `[16,5,6,2,14,1,16,0]`. The predicate is the unchanged
`N228SpatialEightB.RightCaps228 R s`, with complete physical acceptance
at every original phase, including 227 to 0. The 228 cap words remain
independently indexed. **P196 remains UNDECIDED.**

Latest fully verified source: `11ebe0a704032335ad923a54fc8c1afb23370cd1`.
The later validation branch contains pending numerical certificates 和
compiler repairs. At `7a379d6459a7461927c903b7f8144970b60b9b27`, the
framework build compiled Check, PrefixProjection, Physical, PrefixOrbit,
IndexedCheck, Orbit, Hierarchy, Assembly 和 HeadFromDomains. Its full
build failed at the ambiguous Frame name 和 reserved `at` declarations;
official replay did not complete. Latest local Hierarchy/Assembly remove
an unnecessary terminal-domain premise 和 need a fresh gate.

## Exact physical projection

For retained prefix A of length k, write the source cap as A ++ z :: T.
The next coefficient z belongs to Fin19. The omitted arbitrary suffix T
contributes its actual reverse carry b, which belongs to Fin2. The existing
`RenewalPrefixBarrier.take_window_prefix` gives exactly

```text
take (targetLeft.length + 8 + k) (rightPrefixRaw t s A z b)
  = targetLeft ++ word (t+1) s ++ B.
```

Source 和 target retained prefixes have length k. Root width at least
k+1 supplies the next coefficient at every phase through the existing
constant-width theorem. `Physical.actualRow_raw` binds the finite raw
operator to this equation. The four literal row tables must separately
match their original physical frames at every phase. Projected edges
are necessary conditions; arbitrary projected edges need not be realized
by full accepted caps.

## One-level potential certificate

The complete source universe is every p ++ [a], where p belongs to the
preceding verified retained domain 和 a ranges from 0 through 18.
Candidates with zero outgoing edges are included. The potential is the
ordinary total Lean function `PotentialTree.get (code A)`; balance,
sorting, key injectivity 和 producer pruning are not proof premises.

For every candidate 和 every hidden witness z:Fin19, b:Fin2, the checker
reconstructs the exact raw successor. Whenever its target has the prior
verified prefix, it checks

```text
potential(target) <= potential(source)
potential(source) = M OR potential(target) < potential(source).
```

It also checks that potential M implies literal retained membership.
The actual closed trace has weakly decreasing potentials. The existing
`P196.PaperAdjacentOnes.closed_rank_equal` forces equality at every edge,
hence potential M 和 literal retained membership everywhere.
`prefix_level_membership` formalizes this implication, retaining previous
membership, every original phase check 和 root width at least k+2.

## Exact computational reductions

`IndexedCheck` uses a total target index with an independently checked
cover of every required prior prefix. Extra keys or code collisions add
obligations; they cannot discard an actual target.

`rowCheckB_of_chunks` requires `parts.flatten = source.prior`. Each chunk
retains the same potential 和 retained domain, preserving the exact source
universe while bounding the compiler workload.

For zero-crop rows, `raw_take_short` proves that the retained window
depends on z,b through c=(z+b)/10. The original finite bounds imply c<2.
`step_eq_short` transports the resulting two-carry loop to the original
38-witness loop. Moving-crop rows retain the original enumeration.
Source-prefix lengths are explicitly checked. `Packed` expands ordinary
literal data into a total potential; the same inequalities still have
to pass kernel checks, irrespective of the producer's intended ranks.

## Hierarchy 和 physical exclusion consumer

`prefix_hierarchy_kept` starts from actual empty-prefix membership. For
depth d it requires kept-to-next-prior inclusions for k+1<d, every phase
checker for k<d, 和 actual root width at least d+1. The endpoint is actual
prefix length k+1 in the literal level-k kept domain. A dummy terminal
domain is unnecessary.

For width w from 4 through 7, choose d=w-1. Phase zero then supplies the
actual prefix of length w-1. The short-base check appends every possible
last coefficient 和 rejects eight complete original acceptance steps.
`rightNext` proposes the unique successor while `rightAdvanceB` retains
the full acceptB, including both guards 和 the entire target border.
Every actual 228-cycle would supply these eight accepted steps. Widths
at most 3 have separate complete finite checks.

For width at least 8, choose d=7. The literal head test is
`head? = some (cell t s)`, excluding empty prefixes even at cell zero.
`bulkHead228_of_prefix_domains` gives the actual matching free head.
The verified peeling theorem removes that head, preserves complete
acceptance 和 lowers the cap width. Exact time-114/spatial-shift-4
covariance transports the four cut representatives to every cut without
identifying cap words at different phases. The established descent
theorem then combines short-width rejection 和 large-width head forcing.

`no_right_caps228_of_literal_hierarchy` is this conditional composition.
Its finite premises remain explicit until their complete literal inputs
have passed compilation, official replay 和 axiom audit.

## Numerical obligations 和 preserved failures

The complete four-cut/seven-level computational catalog is
`SPATIAL8_CERTIFICATE_CATALOG.json`, SHA256
`b8fd5b7cd7ae381098aa2787f720a3013bbf7ece2078bcbaa74dec726eda6f55`.
All raw certificates are remotely preserved. Computational success does
not discharge the corresponding Lean premises.

The monolithic width-three leaves 和 Cut0 short-base leaf exceeded 8 GB.
Their exact sources 和 failed receipts remain saved. The bounded pilot
`ShortBases.Chunks.Width3Cut0.First06` retains all 361 remaining input
pairs 和 the original eight-step predicate. Its result does not establish
any untested slice.

The deep prefix pilot is cut1/depth7/phase84 chunk000: 16 prior prefixes,
304 source extensions 和 608 compressed carry cases. The complete phase
source has 11 chunks. Every chunk, every remaining phase, hierarchy
binding, short-base rejection 和 final head test still requires its own
exact source-bound verification.
