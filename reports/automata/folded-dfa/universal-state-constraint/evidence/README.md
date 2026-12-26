# Actual196 universal state constraint

Status: canonical compilation, one fresh official kernel replay, and both owned endpoint axiom audits passed. The source-bound receipt is verification.json; P196 remains unresolved.

For an arbitrary number N of total pair-reading states, the original full-word closure, safety and accepted196-seed assumptions force at least one of these inequalities:

- run([13]) differs from run([9,16]).
- run([6,10,4,4,6]) differs from run([18,7]).

The checked time19 positive has center coefficient4. If the second inequality fails, its accepting final flag transfers to([18,7],some4). The existing exact physical transition produces([9,16,11],none). Its shared suffix[11] with the existing rejected word([13,11],none) then forces the first inequality. The auxiliary endpoint exposes that last transfer directly.

The earlier21-state proof used finite coverage to force both equalities. This new statement retains the consequent disjunction for every N, including21 and larger. It makes no claim that either equality is separately impossible, that a21-state model exists, or that P196 is resolved. No trajectory, arithmetic search, SAT query, or active worker input is changed.

The single imported module is already verified on canonical main at679f0fd3b83168d6055bae55d3933a1ebafd38e7. Existing proof sources, verifier, scanner, toolchain and gates are unchanged.

## Canonical endpoint map

[The two-entry registry](../../../../../lean/registry.d/Actual196UniversalStateConstraint.json) maps both declarations to [UniversalConstraint.lean](../../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/UniversalConstraint.lean). `transfer_acceptance_separates_prefixes` assumes original `Closed`, `Safe` and acceptance of the explicit transfer word `⟨[18, 7], some 4⟩`; it needs no seed-acceptance premise. `actual196_necessary_state_disjunction` instead assumes original `Closed`, `Safe` and acceptance of `⟨[7], some 18⟩`, deriving the transfer acceptance if the second state inequality fails.

The [21-state packet](../../21-state-lower-bound/evidence/README.md) supplies the imported exact transfer step and rejected final word. This extension does not impose `N ≤ 20`, strengthen the original invariant premises, or make either disjunct independently necessary. [The exact receipt](verification.json) and [publication summary](canonical_publication_summary.json) record source `15fc990405d4c6cd236e9e56cf5ef67dc127d6a5`, run `51569912654`: one changed module, one fresh official replay and two endpoint audits. Its scope is separate from whole-tree composition.
