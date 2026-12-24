# Inactive projection-first cost comparison

This extends the completed saved-set assessment at `d9510a58a271853aadc9e30cda09de7e00df08a2`. The exact source reuses its saved root support masks; it does not recompute graph edges, tuple support, global propagation, or a query.

## Observed costs

All counts use the original 28,096 variable identities and original bit vectors. No auxiliary variable is allocated and no CNF payload is emitted.

| Necessary restriction subset | Clauses | Clause-body bytes |
| --- | ---: | ---: |
| Root coefficient exclusions | 1,240 | 39,134 |
| Above plus residual pair exclusions | 1,520 | 55,347 |
| Above plus residual triple exclusions | 28,760 | 2,355,542 |
| Above plus residual four-tuple exclusions | 164,200 | 17,714,340 |

The full direct Fourth/Fifth deletion union costs 214,200 clauses and 23,097,282 body bytes. Saved-set factoring alone costs 173,200 and 18,560,013. Projection-first factoring therefore saves 50,000 clauses and 5,382,942 body bytes against the direct union, or 9,000 clauses and 845,673 bytes against factoring alone.

The 1,240 coefficient exclusions affect actual columns 18,19,20,21 in counts 60,1,020,160,0. A coefficient exclusion is usually a five-literal clause, not a one-literal SAT unit.

## Exact preservation boundary

The checker pins `assess_tuple_costs.py` at SHA256 `335d10773b3708d9f1a5c52f83d3cc6979fa5c1923cc1961c4f77bfa72d74d7d` and the saved support result at `adfb2cd0148511f39c417b91c125c9475dc66fade4f69c55ce4c31e4d1c41663`. It checks that every final Fifth state remains represented in the frozen root and that the saved support masks repeat by clock phase. This repetition concerns the necessary support sets; actual row variables remain independent.

Only a copied root-domain list is narrowed, while the original bit vectors are retained. Skipping a residual tuple after this narrowing is justified only when every explicit unary exclusion is also included. No conditional frame mask is used to omit a global clause.

The preserved full result contains per-family and per-row costs. `projection-first-assessment.zip` contains the executed source, full result, and hash manifest. No running source, frontier, base CNF, proof stream, or learned continuation is modified.

## Formal status

The physical and actual-row claims are the parent-owned Fourth/Fifth Lean packages, including `caps_fourth_domains` and `caps_fifth_rank_domain`. Fourth's exact mathematical gate at `cf919770128ead79475e4d0338d8d035ab9d7f07` passed 15 builds, 15 fresh official replays, and 23 endpoint audits. Its diagnostic export parser still requires a compact-JSON repair before this lane consumes the accepted arrays. Full Fifth finite/consumer acceptance is a separate outstanding prerequisite.

This checkpoint is a computational cost assessment, not a new theorem, candidate cap, refutation, or P196 resolution. Tuple-local support and smaller representation do not establish stronger CNF propagation or a faster solve. Every optional restriction remains inactive.
