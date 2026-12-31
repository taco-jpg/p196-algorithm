# Priority distinct peer: BFixedZeroInvariantHeads

Status: SOURCE_ONLY_UNCOMPILED. Selected source30d41d09e3c0ce77a40653476818d5f5e31df402; full1a87670136592e1d5603fbecb965cfe971ff1dc4; importedf77e587d8ed9bbff5c3c90129ad5cd9a2857b2e5; pland742ade921cb3aea7e0e5d47d7d267d170b3330e.

The reproducible peer passes42 checks with0 findings. The review is distinct from the consumer author. This reviewer authored the pending generic early-head helper; that helper has the separate independent parent review49653621802fe374d2650df0cae8d0b96205990c. No Lean parser/compiler/kernel ran.

## Exact interface and mathematical review

1. FixedZeroAbsentHeads is exactly the requested ordered list of11 triples. It is value-for-value identical, including order, to the bad list in Root's new graph data69843eb286c02912ac03ba065d55767415d68847. The root graph/inverse computations were not rerun.
2. The exact wordCode keys in that order are11992,12001,7312,7118,8194,8196,8811,7842,7101,7103,7054. Every key is absent from every node of the original4194-key invariant.
3. The independent read-only key scan includes both original leaf data files and the15 keys in top tree46db660016cf59b08212b170d08a1fcf6f1dd273. There are4194 unique keys total. This uses the original data unchanged; it does not generate a new forward invariant or replay its closure proof.
4. The private lookup theorem has only the exact list membership premise on w. Simplifying List.mem_cons expands the11 heads into11 disjuncts. The rcases line contains exactly11 branches. Each branch substitutes w using its own equality and runs ordinary decide on the corresponding original lookup.
5. The multiline all_goals block applies both subst w and decide to each branch. Reusing the branch identifier h is correctly scoped by the disjunction cases.
6. The new Fin100 predicate excludes all11 heads from earlyHead. Directly reading the accepted original100 digit rows confirms no matching head. The accepted row canonicality, orbit identities, and step proofs are reused through the existing helper; none were regenerated.
7. The public theorem takes only t,W,d, the supplied Canonical(orbit196t)dW, and exact prefix membership. There is no extra width, time, or first-digit guard.
8. For100<=t, accepted late_prefix_mem is applied to the SAME t,W,d,can. Its membership refers to exactly the same wordPrefix(columnSum d W)3 used by the caller and the missing lookup. Unfolding Forward.Mem then yields the impossible Boolean equality.
9. For t<100, actual_early_head_eq is applied to the SAME canonical representation. Rewriting the caller membership gives precisely the private original-early absence contradiction. The two time branches are exhaustive.
10. The full audit repeats the complete public theorem type and the entire literal public list definition. It opens the correct public namespace for FixedZeroAbsentHeads. Source/full/imported query counts are0/1/1, with one definition equality.
11. All27 original provider rows are literal copies of the selected early-helper plan7add0354a1a06225923e1b87b98ffe995af41769. The one pending early helper is exactly that plan's selected target. The whole graph has29 nodes45 project edges, all reachable and topologically ordered.
12. The source has no sorry, admit, custom axiom, or native_decide. The pending helper and target retain null objects and SOURCE_ONLY_UNCOMPILED status. Zero native invocations or original-provider proof replays occurred.

## Checker-only correction

The first checker compared stage_query_counts to a three-field object, overlooking the separately recorded definition_equalities=1 field. The checker was corrected to validate all four actual fields. No Lean source, audit, provider row, or plan was edited.

## Significance

This supplies the exact all-clock eleven-leaf exclusion interface needed by the fixed-zero backward rank route. It does not by itself establish the102-node certificate, the actual backward-path construction, exclusion of the six-column root, or P196. Those are separate obligations owned by the root/frontier agents. Native Lean verification remains outstanding for this new consumer and its pending early-head helper.
