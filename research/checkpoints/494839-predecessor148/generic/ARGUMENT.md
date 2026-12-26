# Five-row carry-tagged transport

Status: SOURCE_ONLY_NOT_INVOKED. This packet contains one new Lean module and source/metadata checks. It contains no native result or object.

## Public interface

The finite checker is `fiveRowStepClaim s srcs dsts closedCellB guardR guardS guardT guardU`. Source lists and target prefix trees use index `4*cQ+2*cR+cS`; actual witnesses lie in Fin 2, so the state has eight possible tags. Missing list entries use the empty defaults, which do not add memberships.

For each source prefix and five finite bits, the checker computes the four consecutive prefixes R, S, T and U with the unchanged partialRaw/drop operation. It retains four exact partialEdgeB premises, all four target guards, two clock-one compatibility predicates and two three-row compatibility predicates. It also requires the supplied closed-cell predicate to be false. Its conclusion is membership of S in the target tree indexed by the actual triple (cS,cT,cU).

The actual consumer requires capsB, an original offset b in {0,80,160}, odd s <= 49, and 2 <= k < width. Its source membership carries the actual bits in Q, R and S. Its four guard hypotheses concern those same actual rows at s+1 through s+4. The conclusion retains the actual S, T and U bits. Source49 therefore checks through phase53. Any terminal profile or pair restriction is supplied through the explicit guards.

## Local closed-cell condition

prefixBoundary computes the low exits from the four actual prefixes and unchanged left ports. It retains the five inward carry arguments. The delayed high digits are (R.last+cR)%10 and (T.last+cT)%10. The positive-depth and actual row-length arguments justify both last-index conversions.

The caller supplies:
`forall boundary, closedCellB boundary = true -> CaseClosed boundary`.
No selected finite aggregate is imported. The existing selected predicate, an extension by additional closed cases, or any other sound predicate can be used without changing this module.

prefixBoundary_actual identifies the computed record with ClockZeroFiveRowBoundaryCompatibility.boundaryAt on the same Q/R/S/T/U. prefixBoundary_offset changes only the known physical left ports for offsets 0/80/160. caps_closedCellB_eq_false then invokes the original five-row cell supplier through caps_closed_impossible. It neither chooses independent omitted coefficients nor assumes a saved state exists.

## Alignment and actual transport

At odd s, advances at s and s+2 are zero. The advances at s+1 and s+3 sum to one. Prefix depths are k, k, j, j, k-1, where j=k-advance(s+1). The final identity j-advance(s+3)=k-1 is proved by the two odd residue classes modulo4.

Each of the first four bits is bounded by the corresponding actual partial edge. The fifth bit is bounded by the actual final row's normalization. The four generated prefixes are identified with the four actual prefixes before applying the finite certificate. contains_mem supplies only the existing tree-membership soundness.

## Provenance and limitations

The first prepared source8da43 and interface084e are retained as uninvoked history. The generic successor e20e removes the selected finite import and changes13 confined regions; the complete whole inverse is retained. Four core definitions, including prefixBoundary, are byte-exact.

The import graph contains95 P196 modules:87 original records inherited unchanged from the peer-closed Native7 restoration and8 new/pending source modules. The five Native7 source dependencies have no outcome authenticated by this packet. The passed Std2 af730 import retains its existing bounded-gzip/raw verification requirement. No original payload was acquired, decoded or installed.

There are15 complete declarations,34 complete called-API records and3 axiom-print commands. The618 author checks concern source text, hashes, complete inverses, API identities and the exact import graph. They do not establish Lean elaboration or kernel acceptance. Independent source review remains pending.
