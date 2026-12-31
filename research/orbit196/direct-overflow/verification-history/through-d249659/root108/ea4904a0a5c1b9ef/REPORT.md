# Exact FwdW3 graph and new 621/1243 deletion delta

Status: completed pure computation; no new Lean-native result. The original accepted 4,194-key certificate is reused without proof replay.

## Original identities and actual scope

Every node in the two A124W3Data sources and A124W3Tree is parsed. All 4,194 keys are distinct and ordered, have rank zero, and decode to three coefficients in base 19. The accepted ForwardPrefix.late_prefix_mem covers every canonical actual orbit representation at time t >= 100, with no public width premise.

The code starts from 1 and folds by a -> 19*a+d: a triple [x,y,z] has key 6859+361*x+19*y+z. These are column sums. [1,10,11] is distinct from the palindrome entrance [11,0,11].

The complete transitive closure of P196.Direct196Overflow.ForwardPrefix has 26 providers and 41 project import edges; Std is its only external root. Every complete record is literally equal to the corresponding old124 provider record. original_accepted_closure.json retains original source/object/authority fields and existing paths. No provider recovery or native action is needed for that closure. Source pins were inspected; this packet does not claim fresh object-byte verification.

## Requested membership and deduplication

Present: [6,2,1], [12,4,3], [3,7,7], [1,10,11], [5,9,5], [2,9,12], [2,14,12].

Absent: [3,2,8], [6,4,17], [3,3,5], [6,6,11], [12,13,3], [3,3,8], [6,6,16], [12,13,12].

Both [11,0,11] and [11,11,0] remain members. requested_membership.json preserves each encoded key and exact BST lookup path.

The absent keys are already excluded at actual time t >= 100. No absence before time 100 is inferred. No new late-exclusion credit is claimed for the pending all-time 335/338/1213-family endpoints. Their unrestricted early-time scope is a different statement.

## Transition semantics and deletion

Low digits scan left-to-right from carry zero. Reflected digits scan right-to-left from e in {0,1}. If the final outer carry is one, prefix the reflected digits by 1 before summing and truncating to three cells; otherwise align them directly. The actual e is the carry at L-3, not a new witness. All 8,388 edges have endpoints in the old tree.

Protect the actual initial q100=[8,8,13], key 9912. At each synchronous round remove a noninitial node only if every original incoming edge starts at a removed node.

New-only seeds [6,2,1] and [12,4,3] remove [12,4,2] in round one. Exactly three keys are removed and 4,191 remain.

Combined with Root95's accepted [11,7,3], [5,13,11], [2,16,15], round one additionally removes [5,13,12] and [11,7,4]; round two removes [11,7,5] and [11,7,6]. Exactly ten keys are removed and 4,184 remain. Root95's seven-key result is existing work; its closure alone was not recomputed. Root has supplied the separately accepted seven-removal source/commit locators additively. Their new formal extension is owned by Root95.

The Root95 seed APIs require own width at least five. At each late actual row the accepted canonical N100 representation and iterPairs_width_ge give width at least 47. This guard justification is a source-level consequence here, not a new checked theorem. The original seed acceptance remains exactly three gates with 900-second, 3-GiB, single-thread limits; no fourth gate is invented.

## Both palindrome entrances survive

In both residual graphs:
- [5,10,5] -- e=0, nongrowing --> [11,0,11].
- [5,15,9] -- e=1, nongrowing --> [11,11,0].

Full incoming lists, including distinct carry labels, are preserved. The live 377 chain is [3,1,3] -> [6,2,6] -> [12,4,12] -> [3,7,7]. Its first two edges have e=0 and are nongrowing; the last has both e values and is growing.

[10,18,11] retains [5,9,5] with e=1. In the combined graph [2,9,12] retains [11,7,14] with both bits; [2,14,12] retains [1,7,6] with e=0.

Membership or an abstract path does not establish actual occurrence. Each residual graph file includes the induced live edges and the blocked edges from surviving nodes into excluded nodes. Neither residual set is claimed unconditionally forward-closed under both bits: actual exclusions constrain usable edges.

## Reproducibility and limits

survey_graph.mjs parses all literal tree definitions. prune_delta.mjs implements synchronous deletion. crosscheck.mjs uses separate textual key extraction, direct three-cell equations, and queue/indegree deletion. All 8,388 edges and both fixed points agree. The actual validation contains 4,266 successful parsed-tree checks plus 11 successful second-implementation checks, zero failures.

Both implementations were written and executed by the same reviewer. This is an algorithmic cross-check, not a separate-agent peer. validation.json preserves the actual check arrays. original_graph.json contains all original nodes/edges; residual_new3.json and residual_combined10.json contain complete residual sets, induced edges and blocked edges. pruning_results.json contains exact deletion rounds, incoming evidence and watched obligations.

No Lean invocation, checker action, accepted-certificate replay, object download or rebuild occurred. Root owns the separate all-time1242 source. Root95 owns extension of its already checked finite-removal certificate. The child will separately draft the useful late1213-family REUSE interface from the accepted late_prefix_mem and the two existing absent lookups, with no new late-exclusion credit.
