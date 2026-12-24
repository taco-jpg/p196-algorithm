# Actual temporal relation after seven prefix exclusions

Status: PENDING CANONICAL VERIFICATION. Two complete source drafts, six public endpoints, parent source review PASS.

# Refining the retained temporal tables with the seven existing tuple cuts

Status: source-complete draft; no compilation, official replay, or axiom
audit has run. The parent owns activation and canonical verification.
No existing source was changed. No new state-space census, transition
classification, control run, solver, or producer mutation was performed.

## Modules and public endpoints

Namespace `W20ScalarT240.PrefixWindowRefined`:

- `caps_keep_prefixB`
- `refined_edge_mem_of_retained`
- `caps_refined_edge_mem`
- `caps_refined_flat_mem`

Namespace `W20ScalarT240.PrefixWindowRefinedTable`:

- `caps_refined_tableB`
- `caps_all_refined_tablesB`

There are two modules and six public theorem endpoints. The source lists
all six with `#print axioms` for the future gate.

## Exact endpoint filter

`keepPrefixB s Q` rejects only these complete observed tuples:

| Phase s | Rejected tuple(s) |
| --- | --- |
|49|[10,3,10]|
|50|[0,8,1]|
|52|[13,8,9], [13,8,13], [13,17,1], [13,17,5]|
|53|[12,18]|

At other phases it is identically true. The proof of
`caps_keep_prefixB` calls the existing actual-cap tuple exclusions and
their existing width-free wrappers. It does not reclassify any finite
domain or reprove the local arithmetic behind those exclusions.

The theorem allows arbitrary s because its other cases are true by
definition. It makes no extra physical claim about rows outside the
observed window. The actual temporal membership endpoints retain the
explicit source range45<=s<=52 and independent offsets b in {0,80,160}.

## Mathematical composition

Let R_s be the existing `retainedEdgeTable s`. Define

```lean
refinedEdgeTable s =
  (retainedEdgeTable s).filter fun e =>
    keepPrefixB s e.1 && keepPrefixB (s+1) e.2.2
```

Products are right-associated: (Q,c,Z) means (Q,(c,Z)). Both endpoint
filters inspect fields of the same existing triple. The inward carry c
is retained without modification or a separate witness choice.

For an original accepted `capsB width rows`, the existing width theorem
gives width>=4. The original retained-edge theorem supplies the actual
triple with

```lean
Q = (rows.getD (b+s) []).take (profileWidth s)
c = highCarry (b+s) (rows.getD (b+s) []) (profileWidth s)
Z = (rows.getD (b+(s+1)) []).take (profileWidth s - advance s)
```

The existing tuple exclusions prove the source filter and the successor
filter. The elementary identity

```lean
profileWidth (s+1) = profileWidth s - advance s
```

aligns the successor's own observed width with Z. This covers the two
moving crops at48 and52. Standard list-filter membership then proves that
the exact same actual triple belongs to the refined table.

`refinedFlatTable` maps the original `flattenRetainedEdge` over the new
table. Its actual-cap theorem therefore preserves the exact order
Q ++ [c] ++ Z, with no new serialization convention.

## Boolean binding

The second module reuses the existing `edgeTupleMatchesB`,
`AssignmentAgrees`, `InwardAssignmentAgrees`, `coefficientId`, and
`inwardId`. No coordinate function or tuple predicate is redefined.

For width23, the semantic coordinates remain

- X[t][j] =23*t+j;
- H[t][k] =22320+24*t+k.

At an actual source time t, the selected tuple has source row t, its
actual inward carry at k=profileWidth(t mod80), and target row t+1 with
length k-advance(t mod80). The same tuple witnesses every Boolean field.

`caps_all_refined_tablesB` checks all240 original row IDs and activates
exactly the24 source edges with45<=t mod80<=52. The phase remainder
selects only the relation and its dimensions; it never identifies rows
or carries from the three different laps. These windows end by source
time212 and target time213, so no wrap is inserted into this consumer.

The width23 Boolean theorem retains both original assignment-agreement
premises. This is a semantic necessary-condition theorem. It asserts no
binary allocator, CNF serializer, propagation-equivalence, cap-existence,
or P196-resolution result.

## Deliberately narrow private reuse

The old modules make several elementary conveniences private. The new
sources repeat only:

- the elementary45..52 width argument from
  PrefixWindowEdges.retained_width_step;
- the actual-prefix Boolean matching proof from
  PrefixWindowEdgeTable.actual_prefix_matches;
- the small profile-width bound from PrefixWindowEdgeTable.width_le23.

These copies are attributed in the source. No existing finite transition
proof, normalization proof, full-cap bridge, or domain enumeration is
repeated. The only new literal arithmetic decisions are the same tiny
width/clock cases.

## Dependencies and checkpointing

The seven source packages preserved at checkpoint
aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec remain unchanged. Their own canonical
verification and the active profile dependency gate remain separate
requirements. The manifest pins their exact source hashes.

The parent will decide activation after the separately owned existing-data
filter control reports its result. This package contains no control run or
new table export. All actual source work is saved in this persistent
workspace folder, ready for the parent's remote checkpoint.
