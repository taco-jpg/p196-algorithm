# Actual59101599 attachment: bounded metadata union peer

Status: PASS_METADATA_ONLY_SOURCE_ONLY_UNCOMPILED.
Reviewer: /root/lean_environment/cell_peer.
Scope: exact selected metadata union only. No new source/proof review is claimed here.

## Exact inputs

Repository: taco-jpg/p196-algorithm.

- RootExact9 plan: 653a0d5ec741a8c5470dc270e41245a184e15fd6, 526583 UTF-8 bytes.
  Selected target source: d8078ebab3bf814a1587f8b88053fb543d2924b3.
  Existing source peer: 991733f65bd34b4f5baeba27ad940dc63ac2ad8f; reference only, no replay.
- Baseline plan: 8c8d9e68af52571b9cf81a71ed7697521f449e91, 190954 UTF-8 bytes.
  Selected target source: af655d0b5206008aecc6da4421c93cb7f6d7033f.
- Coupled plan: 42ee6091b84a7f2f3f893d10a502a50f2133474d, 203612 UTF-8 bytes.
  Selected target source: 2417f58c10f8d2da11d66f6ecbb54166e6fd1cdb.

The three exact target source identity triples, all eleven pending source locators, original row JSON pointers, and all measured counts are recorded in the actual-results artifact. No inherited provider/source bodies are duplicated here.

## Findings

All three plan pairs share exactly 124 qualified provider rows. Every shared whole JSON row compares equal with JSON.stringify, including original source/object identities, authority records, paths, and location fields. Separate comparisons of bytes, SHA256, and Git blob identities also match. Shared graph entries comprise the same 124 nodes and identical ordered import lists.

There are no pending-source node overlaps across the three plans, no row/graph import mismatches, no metadata conflicts, no missing project dependencies, no duplicate imports, and no cycles. Every input topological order and declared graph count checks successfully.

The selection recipe retains the entire RootExact9 /providers table literally: all 153 qualified rows. It retains Root's five pending rows, moves the RootExact9 target to pending unchanged, retains the baseline target as pending unchanged, retains Coupled's three pending rows, and moves the Coupled target to pending unchanged. This gives eleven pending rows, all still SOURCE_ONLY_UNCOMPILED with object:null. No authority or pending status is synthesized.

The fresh counting node imports Lean and these three project modules:

- P196.Direct196Overflow.BFiveNineTenFifteenNineNineNongrowing
- P196.Direct196Overflow.BTwoFourteenFourteenSeventeenNineSixth
- P196.Direct196Overflow.BOneSevenSevenEightNineCoupledSeventh

Whole retained graph: 153 qualified + 11 pending + 1 fresh target = 165 nodes; 251 project import edges; 16 standard-root import edges. Standard roots remain Lean and Std.

Reachable minimum: 152 qualified + 11 pending + 1 fresh target = 164 nodes; 250 project import edges. The sole retained but unreachable qualified row is P196.Actual196FiveFamilyFinalFReuse, at Root plan /providers/P196.Actual196FiveFamilyFinalFReuse. Its graph row imports P196.Actual196FourteenEZeroOriginalExclusion. This unused row remains in the whole qualified table.

The complete symbolic recipe adds five existing nodes and five project edges to Root's 159-node /243-edge graph, then adds the fresh target and its three project edges. No Low11, SourceOrder, or unresolved Low11 frontier is introduced.

## Schema variants and alternatives

No alternative source/object identity or authority row conflict occurs among these selected plans. Literal schema differences remain intact:

- 130 Root qualified rows use source/object git_blob keys; 23 use blob keys. All three-part identities are well formed. The checker recognizes both keys without rewriting rows.
- Root pending rows use full_theorem_count; baseline and Coupled rows use full_theorems.
- Existing authority_status, original_source_plan, author_packet, and independent_source_peer fields remain where originally present.

The author's c1/a1 clarification identifies two disjuncts inside the unchanged af655 baseline predicate. They are not alternative metadata providers. This metadata report preserves the exact af655 source pin and makes no new assessment of those predicate bodies.

## Executed checks and limits

56 new static metadata checks passed; 0 failed. The code is pure V8 over the three exact fetched metadata texts. It reads only metadata identity pins, never object payloads. Native actions: 0. Source-body reads for this union review: 0. Parent proof/certificate replays: 0. Source edits, host actions, ref updates, or external messages: 0.

The fresh node is an explicit symbolic counting placeholder with no source pin or completed target record. These results describe the selected metadata union and its exact reachable minimum; they do not claim compilation or native readiness.

Unique artifacts:
- Checker: c37186e50be9874f475cf39c204fea6c35309373, 8003 bytes.
- Actual results: 30ccdaa2ef63c3985e31a3f0b87b4f0bfd8cef5d, 12662 bytes.
Both artifacts were fetched back through the Git connector and compared exactly with the published UTF-8 bodies.
