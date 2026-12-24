# Exact finite pair certificates

The new module `P196.Actual196NongrowthAdjacency.ExactTable` closes two specific finite verification gaps in the original adjacency analysis.

`pair_witness_correct` checks one saved three-state witness for each of the 169 compatible coefficient pairs. `compatible_iff_two_edges` combines those witnesses with the existing necessary direction. Its consecutive edges share the identical intermediate ProductState, hence both carry components.

`product_edge_count` proves `productEdges.length = 166`. This list traverses every label in Fin19 and every ordered pair of ProductState = Fin16, retaining exactly edgeB = true. No saved edge list is used in this count.

`edgeB_iff_original_local` proves the finite Boolean edge is equivalent to two ORIGINAL Local transitions with the first output reused as the second input and final output at most 9. The remainders make both outputs automatically valid Fin19 symbols. `pack_first_second` identifies the recovered product state exactly. `compatible_iff_original_adjacent` establishes the table's exactness for two original columns with both carry tracks shared.

These are finite local-carry witnesses. The converse asserts no terminal boundary conditions, central constraints, physical integer realization, sufficiency for longer words, or all-time conclusion for 196. Profiles supplies only the necessary actual-history direction.

The extractor reads only frozen product.json, SHA256 `4ebb31ddbe805a262cc80cd0dcabd9e1760dcd9d266308cf3cb816471f2fca75`. It chooses matching existing edges and base16-encodes their three states; it never recomputes the original graph or transitions. Lean checks all chosen witnesses against original edgeB.

Two earlier strict compiler attempts exited 137 with no object; their sources, commands and logs are preserved. The successful strict attempt uses an array encoding and 19 small row proofs instead of a large two-Nat pattern match. It completed in 21.762394612 seconds, exit 0, under 8 GiB / 1200 CPU-second limits. Source SHA256 `984f9a5c94c1548e76238c3ad321323f324b29a2f6b1b87f769ed687f6ff9ac6`; object SHA256 `8051d9614f4dc512de35b51667a2d5dfc08d9936eb279eb76dbae50ce87c868f`.

Final local verification: strict compilation, official same-object replay and imported six-endpoint audit all passed with exits 0/0/0. The final stages completed in 2.122432384 and 0.316826548 seconds respectively, with identical source/object hashes before and after. All six endpoints use only propext and Quot.sound. The original strict pass was reused without recompilation. The final stages used the preserved Lean 4.19 runtime after an executor reset, one CPU, 8 GiB address space and 1200 CPU-second limits. Actual commands, binary hashes and raw logs are in exact-table-official-replay.json/.log and exact-table-imported-audit.json/.log; exact-table-verification.json records the complete result. The source/object checkpoint is 4163b075b939a4b2259cdfe47cf6911d153353b5; publication of these final receipts is a separate immutable increment.
