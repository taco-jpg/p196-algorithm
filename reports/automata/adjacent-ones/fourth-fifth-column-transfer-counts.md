# Adjacent-ones fourth/fifth-column transfer counts: exact source coverage

## Registered source statements

| Source statement | Lean endpoint | Precise meaning |
|---|---|---|
| [`Agent12FourthColumnAllK`](../../obstructions/overflow-schedules/repeated-11000-fourth-column-transfer.md), exhaustive finite graph lemma: displayed eight-state matrix | `four_weights` together with `mem_fourEdges` | Each entry is derived from a duplicate-free list of full actual local carry realizations, including the third-column label. |
| Same source, all-k deduction: `F_k=trace(M^k)` | `exact_four_trace_count` | A complete duplicate-free enumeration of all genuine four-column histories, for every positive `k`. |
| Same source: integer form `F_k=4^k+T_k`, `T_0=2`, `T_1=8`, `T_(n+2)=8T_(n+1)+24T_n` | `exact_four_count` | The unbounded exact count in the source's stated integer recurrence form. |
| Same source: `det(xI-M)=x^5(x-4)(x^2-8x-24)` | `four_characteristic_factorization` | The determinant is defined by its Laplace expansion over integer polynomial coefficient lists. |
| [`Agent12FifthColumnAllK`](../../obstructions/overflow-schedules/repeated-11000-fifth-column-obstruction.md), finite transfer lemma: displayed three-state matrix | `five_weights` together with `mem_fiveEdges` | Weights retain the third label, the complete fourth path, and the complete fifth path. |
| Same source, all-k conclusion: `F_k=trace(M^k)` | `exact_five_trace_count` | A complete duplicate-free enumeration of all genuine five-column histories. |
| Same source: zero for odd `k`, `2*6^(k/2)` for even `k` | `exact_five_count` | Every positive `k`, with no repetition cutoff. |
| Same source: `det(xI-M)=x(x^2-6)` | `five_characteristic_factorization` | Exact characteristic determinant and factorization. |
| Same source: odd-block obstruction, with actual even-block realizations | `source_five_exists_iff`, `actual_five_exists_iff` | Literal source and existing `TStep` prefixes exist exactly when positive `k` is even. |

The fourth-column radical expression is represented by the source's equivalent integer recurrence. This package does not separately introduce real numbers, eigenvalues, or a theorem interpreting square-root notation. The complete integer count itself is proved for every positive exponent.

## Genuine history data and complete temporal correspondence

`FourHistory` and `FiveHistory` require only the genuine `Realizes` traces, successive actual outgoing ports, temporal closure of every spatial coefficient, and the original first-column positivity condition. Their first three columns use `PaperAdjacentCounts.ThreeHistory`, which derives the printed coefficient patterns from arbitrary actual `TStep` prefixes. The raw counted predicates do not assume those patterns, boundary states, matrix weights, or a transfer recurrence.

`openFour_split` and `openFive_split` peel an arbitrary complete history into its first five-time block and its remaining history. Their converse joining theorems glue every valid block to every compatible tail. `takeTrace` and `dropTrace` preserve the initial/final coefficient and every recorded coefficient, carry, and port. The head/tail recovery identities make the encoding injective; complete splitting makes it exhaustive. This is a correspondence of the full carry-labelled data, not just coefficient walks.

The fourth local data are the two third-column free carry bits and a complete fourth-column trace. The fifth local data also include the complete fifth-column trace. `mem_fourEdges` and `mem_fiveEdges` prove iff membership in the recurrent edge lists from the literal carry relation. The lists have no duplicate data and lengths 80 and 8, respectively. Consequently a weighted edge counts distinct original carry choices even when their coefficient endpoints coincide.

The fourth rank is 2 at coefficient 0, 1 on `(6,7,8,9,15,16,17,18)`, and 0 elsewhere. Every possible five-time fourth transfer is kernel-checked for nonincrease, with equality forcing both endpoints into that eight-state set. Fifth-column recurrence uses the frozen exhaustive joint-rank certificate for `((9,9),(15,0),(15,9))`. The generic history proof derives recurrent membership from closure; it is not an extra premise of the count endpoints.

`FiniteGraph.walks` enumerates actual edge data. Its no-duplicates and membership theorems are proved for arbitrary walk length. Each weight is the length of a filter selecting the source/target pair, and grouping the exact outgoing edge data proves the usual matrix-power recurrence. `HistoryModel.exact_trace_count` transfers that enumeration to raw histories only after genuine splitting, joining, rank, and head/tail proofs are supplied by the concrete models.

## Source and existing-transducer bridges

`source_prefix_four_counted` and `source_prefix_five_counted` pack every original source prefix into the complete lists. They reuse the frozen restoration of only those partner digits that the source does not inspect at nonoverflow times. The finite coefficient/carry data are preserved. Conversely, `source_four_realization` and `source_five_realization` construct original source prefixes for every listed history and return exactly that history after packing. `four_pack_roundtrip` and `five_pack_roundtrip` prove the direct port-prefix round trips as well.

`actual_prefix_four_counted` and `actual_prefix_five_counted` use the existing actual `TStep` bridge, whose chosen Boolean carry equals the outgoing state's actual high carry. Every constructed port prefix also lifts to `TStep` with its mismatch flags restored. Thus the count is not conditional on a newly postulated scalar recurrence.

The counted objects are finite original-time coefficient/carry histories with their derived ports. Total-function values outside the observed interval, unrecorded nonoverflow partner digits, and mismatch flags do not create extra histories. Time origins and third-column carry labels are retained; no quotient by rotations or by primitive period is taken.

## Matrix arithmetic and checking resources

The fourth matrix's small cached powers are each proved to equal actual powers by checked one-step multiplication. Its resulting power relation is propagated to every exponent by induction and summed on the diagonal. The first four trace values and the same integer recurrence identify the full fourth count. The fifth matrix identity `M^3=6M` similarly gives the odd/even formula for every positive exponent.

Characteristic polynomials use the defining signed Laplace expansion. Four-by-four minors are checked in three bounded certificate modules; the larger minors are assembled with explicit Laplace equations. Polynomial operations remain ordinary definitions and every stored declaration is independently kernel-replayed. The local elaboration attributes only keep operations atomic while rewriting already proved minor identities.

## Boundaries and overlapping computational notes

The source's complete transient graph census totals (51/50 fourth labeled/unlabeled edge pairs, 266 fifth participating states, 846 fifth ordered pairs, 2,874 fifth paths, and 264 fifth SCCs) are not registered here. Nor are independent finite control runs in other bases, SCC or necklace census counts, ordinary integer realization, or any decimal Lychrel/196 conclusion. The formalization establishes all closed-history counts through genuine exhaustive local relations without requiring those numerical census statements. The frozen `PaperAdjacentOnes` six-column and all-width exclusions and `PaperAdjacentCounts` root/three-column counts are reused without changes.
