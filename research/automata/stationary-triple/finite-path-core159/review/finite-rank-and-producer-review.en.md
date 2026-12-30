> **English reading copy.** This is a translated presentation of [the preserved source](finite-rank-and-producer-review.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

{
  "schema": 1,
  "review_kind": "INDEPENDENT_EXACT_SOURCE_REVIEW_NO_PROOF_OR_GRAPH_EXECUTION",
  "reviewer": "Serotine researcher 5 / lean_environment delegate",
  "date": "2026-12-24",
  "verdict": "PASS_WITH_EXPLICIT_SAVED_GRAPH_SCOPE",
  "sources": [
    {
      "role": "finite bidirectional deletion-rank Lean source",
      "git_blob": "8cfdf9b7751e9a8735587795e0474a92ac879675",
      "sha256": "abd9c25b6634619025e0a5c61246d04bf13edce10a44d0bb7b1b5a607c5c61d7",
      "bytes": 2610
    },
    {
      "role": "saved graph analysis / rank certificate producer",
      "git_blob": "749d86421f70920def99d4088b2721bb55a804f6",
      "sha256": "ced93dbb3ac0cb67da44864797f022e3f59e3ab344197b9d26ce2547e11d21c3",
      "bytes": 12102
    }
  ],
  "source_binding": "Both retrieved UTF-8 bodies were hashed with Python hashlib; their Git blob hashes match the requested immutable IDs exactly.",
  "finite_lemma_review": {
    "endpoints": [
      "P196.DeletionRank.rank_zero_of_finite_bidirectional_decrease",
      "P196.DeletionRank.rank_zero_in_finite_interior"
    ],
    "statement": "For a path indexed 0..T satisfying the two displayed positive-rank edge implications, an index t with rank(t)<=t and t+rank(t)<=T has rank(t)=0. A uniform bound supplies the second endpoint.",
    "assessment": "Strong induction on the actual rank handles both directions. Each chosen neighbor has positive smaller rank, and the supplied two-sided margins imply the required neighbor margins. Forward use has t<T; backward use has t>0 and uses the actual edge at t-1. Boundary subtraction is justified explicitly. The uniform theorem uses the bound at the actual selected t.",
    "limitations": "No periodicity, bi-infinite extension, physical column margin, graph enumeration, or P196 premise is introduced. This review does not certify compiler or replay completion.",
    "source_scan": "The displayed source contains no sorry, admit, custom axiom, native_decide, or kernel-bypassing declaration."
  },
  "numeric_producer_review": {
    "input_scope": "Exactly the pinned saved graph and saved159 files. The dimensions/counts 24909, 65540, 159 and 421 are source assertions, not independently regenerated observations in this review.",
    "peeling": "The simultaneous layer procedure assigns direction using degrees before removing the complete batch. Degree updates affect remaining active vertices, with explicit underflow checks. Zero-indegree or zero-outdegree vertices affected by removals are reconsidered through the touched set.",
    "certificate_postchecks": "The later traversal checks the two actual deletion-rank implications on every saved arrow, independently of the peeling implementation. It also checks rank zero iff the vertex has the selected core component ID, and exact surviving-ID equality with the saved159 list.",
    "exact_core_binding": "The producer compares selected IDs, decoded rows and the induced saved adjacency with saved159. These checks bind the retained literal subgraph; they do not establish correspondence with StationaryTripleCycle.Step.",
    "arithmetic": "The fixed graph sizes keep degree, layer and path-length counters within Uint32 range. Encoding 2*rank+removed_out is checked below 255; 255 is reserved for invalid dense IDs.",
    "secondary_diagnostics": "The DAG dynamic programming uses checked nondecreasing component labels, absence of equal-label noncore edges, and distinct noncore labels. Prefix/suffix lengths exclude core vertices; fromCore/toCore flags are separate. The reported asymmetric margins and tightness candidate remain computational diagnostics until separately formalized.",
    "no_new_scc_claim": "The code uses the supplied component order. It does not perform a new SCC search. Its deletion certificate conclusion depends on the checked arrow implications and retained-ID equality, not on treating arbitrary supplied SCC labels as a proof.",
    "output_boundary": "A numerical Lean consumer still needs exact literal coverage, rank bounds, the two finite edge implications, rank-zero/core membership, and correct dense-ID decoding. Imported generic theorems do not discharge these data obligations."
  },
  "operational_scope": {
    "rank_recomputations": 0,
    "graph_generations": 0,
    "scc_searches": 0,
    "lean_compilations": 0,
    "kernel_replays": 0,
    "source_hash_computations": 2,
    "code_changes": 0,
    "failed_checkout_cleanup": "repo_recovered was absent after the failed mkdir; no deletion was necessary.",
    "storage": "The four accepted dependency pairs remain in the persistent workspace. No further cloning was attempted."
  },
  "remaining_claim_boundary": "No physical Step coverage, actual First228 consequence, cap witness/exclusion, all-time decimal witness, seed196 verdict, or optimal-margin Lean result follows from this review. Numerical claims remain computational until their literal Lean checks pass.",
  "required_source_corrections": [],
  "accepted_dependency_receipt_blob": "609d94f8cacd5e5302b39bd542354f62b2e4134e",
  "accepted_dependency_receipt_sha256": "69dac3fdba1db3d726bccb99e28a331a0457c44e4ff3db31b2c42fd4de1d3fe9"
}
