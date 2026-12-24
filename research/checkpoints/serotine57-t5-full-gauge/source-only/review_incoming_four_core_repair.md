# IncomingFourCore explicit-prefix repair review

Status: PASS_SOURCE_ONLY_DELTA. No static blocker identified in the reviewed repair. No Lean or official checker process was run.

## Exact recovered bytes

| Artifact | SHA256 |
| --- | --- |
| Historical IncomingFourCore source | 97bca28eded332bf8d0e5f762f55532ba1a137bf1607d25ff459975ab2962ff1 |
| Current IncomingFourCore source | b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab |
| Historical dependency inventory | f8b8eb26d02200b6c61f165a07fc4ba482d36fd013701acc835295da2911519a |
| Current dependency inventory | 9f09efb3e1888bc3987dc8411d1d314f34a1159bc54801c5717dabe734916b40 |
| Current CommonExitWord dependency | 5a0252a4e2aa693cd302f3c2d9a9722974fa69f49a43eed87d71ab5053c12217 |

The complete source change adds the explicit type to the congrArg take-2 equality before rewriting. It exposes the left prefix and the actual original T4 signed-word prefix, removing the lambda-application shape that caused the corresponding actual Common1 rewrite failure. The proof term still applies congrArg to the same full signed-word equality.

A literal replacement check confirms that every other source byte is unchanged. In particular, FourFamilySource, both public statements, original_four_signed_prefix and its entire proof, the source family/parameter, actual exponent equality, boundedness, and original guard predicate are unchanged. The result excludes the two original T4 full signed-word fibres at the exact common quotient/exponent. It does not classify all four-addition returns or assert a trajectory theorem.

The complete inventory change consists of root_source_sha256 and the size/actual-hash/expected-hash fields in exactly two rows: IncomingFourCore and CommonExitWord. Both rows match the recovered actual source files. The 54-node import graph, topological order, 52 existing source entries, ten separate researcher19 modules, and twelve recorded shared accepted-object variants are unchanged. Existing provenance caveats remain intact: this is a source-closure inventory, not a merger of incompatible accepted-object contexts or a new acceptance receipt.

This review was newly saved after recovery from exact historical source and inventory hashes. It records no native compilation, object rebuild, replay, ledger mutation, external publication, or accepted theorem claim. CommonExitWord and IncomingFourCore remain pending their respective actual verification gates.
