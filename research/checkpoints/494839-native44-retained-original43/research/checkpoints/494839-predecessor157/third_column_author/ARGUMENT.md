# Persistent third-column preparation

This packet prepares one new necessary-condition query for the 140 retained parameter tuples. It contains no query result. The mathematical program and the Lean companion remain uninvoked in the author lane. Width at least 15 is an explicit additional premise; the original guarded premise block does not silently acquire that bound.

## Exact recurrence and shorter projections

At a saved phase `s` prefix `p`, append the actual three coefficients `x,y,z` and let `eta` be the actual high carry after `z`. The linked high carries are

```
h2 = (z + eta) / 10
h1 = (y + h2) / 10
h0 = (x + h1) / 10
```

All divisions are natural-number floor divisions. With `L` the low carry after `p`, put `L1=(x+L)/10` and `L2=(y+L1)/10`. At odd phases the new cells add their own high digits; at even phases they add the preceding high digits. The program retains that distinction for all three cells. A moving edge drops the old head; it does not change the order of the three appended outputs after the shortened old prefix.

Projecting away `z` yields the exact two-column recurrence with inward carry `h2`, rather than `eta`. The Lean companion's definitional `three_projection` records this equality, and `projected_inward_le_one` supplies its bit bound. Its actual-row theorem supplies the full three-extra prefix, the nested actual carries, the two shorter partial-edge predicates and the actual output equality for every `s<=52` and `n+3<=width`. All three printed endpoints are source-only.

The recurrence therefore permits pruning by a completed negative one- or two-column classification. It also permits reuse of a completed negative two-column decision with the identical remaining c22/c23/c24 code. A saved positive classification is not an exhaustive list of successful carries: its stored chosen witness never restricts a new third-column choice. Missing lower classifications remain unknown and are not evaluated by this program.

## Same incoming history

The current 596 records retain 146 distinct phase21 preimages and 549 distinct future choices. Their earlier context fields, preimage identifiers, exact phase21 rows and future-witness identifiers remain separate.

Phase21 has clock zero. For a fixed retained row, the three extra outputs depend on that row only through its actual low/high pair at depth12. The new complete image can therefore be shared between preimages with the same two bits. For each used bit pair, it enumerates every three-source-coefficient/one-inward-bit assignment, at most 54,872 new assignments across all four contexts. This is a new depth15 image, not a repeat of the earlier phase20 enumeration. Deduplication retains one witness per complete three-output tuple only after all source assignments for that context have been considered. The old single witness for a two-output tuple is not used as a list of all possible lifts.

Each resulting phase22 triple is joined to its own retained c22, c23 and c24 before the later recurrence is allowed arbitrary actual inward bits. The program preserves all retained earlier-record fields when it removes a future alternative. A root is removed only when no such original record survives.

## Scope and interruption

The exact 124,289 one-column and 38,020 two-column classifications remain immutable. Their phase53 visited masks were checked to be entirely live. Phase53 remains a free terminal at retained depth7; no final cap or scalar-tail condition is added there. Positive paths are only partial-prefix witnesses.

The new work is bounded by 2,000,000 entered states, 500,000 memo buckets, 4,000,000 transition attempts and 30 seconds in the new-query loops. A resource stop returns completed records and retains every undecided original alternative. Pending entries never become negative. A later continuation must import the completed third-column memo in a separately saved successor; restarting the same query is not the recovery procedure.

The historical source `ac8e909...` and its parse-only failure are preserved. The current source removes its invalid strict directive and adds an elapsed-time check in the candidate loop. The complete two-region inverse reconstructs that historical source exactly. The current program passes `node --check`; this did not execute the mathematical function.

## Formalization boundary

The complete source definitions of `partialRaw`, `partialEdgeB`, `norm` and the actual prefix APIs are retained in `CALLED_API.json`. Their coordinate meaning supports the source-level recurrence review. The companion does not claim a complete finite graph certificate or a cap exclusion. Any future negative result still needs actual incoming coverage and finite successor-completeness certificates. Saved edge absence alone is not a Lean proof premise.

The root owns the independent program review and the sole future query. Runtime owns native execution. The existing native scope is unchanged.
