# Exact decimal-column semantics for certificate checking

This package formalizes the arithmetic relation used by the exterior searches.
It supplies an explicit bridge from the five-bit encoding to ordinary decimal
quotients and remainders, followed by induction over the number of appended
columns. It does not supply a concrete unreachable target or a Lychrel integer.

## Local arithmetic

For `0 <= x <= 18` and incoming/outgoing carry bits `a,b`, the encoding uses

```text
residue = x + a - 10*b    in five-bit arithmetic.
```

`residue_valid_iff` proves that `residue.toNat <= 9` holds exactly when
`(x+a)/10 = b`. `residue_is_decimal_digit` identifies the accepted residue with
`(x+a)%10`; `normalized_column` gives the exact natural-number identity
`x+a = residue.toNat + 10*b`. These finite arithmetic facts use kernel reduction.
Underflow in an invalid subtraction cannot silently become a decimal digit.

`local_iff` then handles both normalization directions. At a growth phase, the
next raw coefficient is the lower normalized digit plus the incoming high-side
lag; the outgoing lag is the current high normalized digit. At a nongrowth
phase, the two current normalized digits are added. The proof explicitly rules
out five-bit addition wraparound by bounding both digits below 10.

## Cyclic columns and width induction

`Interface period` holds the lower carries, upper carries, and high-side lags at
the temporal phases. `ColumnStep` uses ordinary natural division and remainder,
with the last phase returning to phase zero. `EncodedColumnStep` uses the bounded
bit-vector equations; `column_step_iff` proves their equivalence.

`Reachable growth width state` starts from lower carry zero, upper carry equal
to the actual growth bit, and leading high-side lag one. Each step appends one
coefficient column. The first appended column must be strictly positive at every
phase; later columns may contain zeros. Nongrowth lag coordinates are unused.
A packed invariant must therefore ignore those unused coordinates when it is
instantiated through this representation.

`invariant_of_reachable` proves width induction. `target_unreachable` requires
three explicit mathematical premises: the proposed invariant contains the root,
every legal column preserves it, and the selected target violates it. A solver's
status string discharges none of these premises.

## Positive regression control

For period 72 with growth clock `(1000)^18`, the positive column
`[10,1,2,5]^18` is checked exactly. Its destination has lower carry one precisely
at phases `t mod 4 = 0`, upper carry one precisely at phases `t mod 4 = 2`, and
zero high-side lag on growth. `KnownRootControl.reachable` proves this destination
is reachable at width one. `accepted_by_inductive_invariant` proves that every
inductive invariant containing the root must accept it.

For comparison with packed solver records, define

```text
G = 0x111111111111111111.
source      = (0, G, G, false)
destination = (G, 4*G, 0, true).
```

The controls concern one exact column, not a full decimal exterior or infinite
orbit. They exposed an invalid reconstructed solver model during this session:
that model excluded the destination despite containing the root. The proposed
unbounded exclusions were therefore withheld. No concrete invariant from those
runs is an endpoint of this package.

## Proof scope

The five modules register nineteen endpoints. Their only foundational axioms are
drawn from the repository's existing allowlist. There is no native decision
axiom, placeholder, opaque solver assertion, or unverified imported invariant.
The U5 cut certificate reuses this relation for its concrete periodic columns;
an eventual complete integer still requires the existing full-cycle checker.

The official changed-file verifier passed on the five new column/cut modules:
source policy, build, independent `lean4checker` replay, and the 27 endpoints of
the two affected registered projects. The 20 new endpoints are the 14 column
endpoints and the 6 U5 cut endpoints. The remaining 7 were already published in
the finite U5 table. The receipt is `calculation/new_structures/boundaries/reflected-five-cut-interface/
cut_verification.json`.

## Exact rejected clause

The archived solver interpretation is explicitly invalid. Its 85-conjunct
interpretation includes the exact top-level clause `(not D)`, where `D` is
`started`. `RejectedStartedClause.lean` translates this single literal clause,
kernel-checks its rejection of the known destination, and proves
`no_inductive_refinement`: a root-containing inductive predicate cannot imply
that clause. This is a proved diagnostic, not a repair of the model.

`calculation/new_structures/DecimalColumnEncoding/` preserves the complete
rejected model, original query, independent audit, literal clause, and source
SHA-256 provenance. The complete SMT AST extraction remains an explicit external
step; Lean proves the translated clause's consequence without claiming to parse
the full solver file. The archived model must never be used as a certificate of
unreachability.

## Open temporal-window projection

`TemporalWindow.lean` proves that each exact cyclic column projects to an open
window starting at any temporal phase. A window with `w` phases retains `w+1`
coefficient values; its two temporal endpoints are not identified. Rooted
finite-width reachability projects with the positive first-column requirement.

The forward-invariant theorem makes every proved root-containing window
invariant necessary for an actual cyclic path. The backward theorem permits
a predicate containing any union of target interfaces. Its indexed version,
`cyclic_completion_passes_window_distance`, states the precise width condition:
if one open step maps acceptance with `r` columns remaining backwards to
acceptance with `r+1` columns remaining, then a full completion of length `k`
from an endpoint accepted at zero must satisfy acceptance at `k` at its start.
This is the mathematical projection used by the target-distance filters.

The generic theorem does not certify the generated BFS tables, BDD translation,
or a particular solver run. Those computations receive separate independent
audits, and a successful integer candidate must still pass the complete Lean
MState/MEdge certificate. No absence result is inferred from a timeout.

The temporal-window extension independently passed the official changed-file
verifier, including `lean4checker` replay and all 19 registered endpoints, in
43.247 seconds. The exact receipt and verification log are preserved in
`calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/`.
