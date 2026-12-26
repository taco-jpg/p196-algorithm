# CacheTrace elaboration repair1 source publication handoff

Published source commit: `9856103a72eda92b0d71a9c72c93ad390d2cc312`.
Root tree: `9deac812b7528aae2ff8524ccd20df52d44891a1`; sole parent: `fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a`.
Source prefix: `reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile`.
Evidence prefix: `reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile_evidence`.

## Exact source identities

| File | Bytes | SHA256 | Git blob |
|---|---:|---|---|
| `plan.json` | 10184 | `374db9e389d3a2a49f1be1da72f71d9ffa146240232f1b468578029b7dc1d5ed` | `e2ad59ad7f580254b3856fbdedfded5630774230` |
| `source_manifest.json` | 56719 | `a2a2ebfd51e080005c798aa7ddadf577635150701a7e47064b22f90d4ed09fdc` | `8d541d68471eb892579b18656e2e5a92357f1b33` |
| `review_request.json` | 13691 | `f9dc5fc4bf351e653c773d2e491a0bc127472f2bf9fb1dd4b6fef6d17847e27c` | `bf4d7bedd9083aa4b39f5a69d23cbe2a09a7cc37` |
| `run_first_compile.py` | 30313 | `c39ff00c6c87f6015d4226f645d256c9fae6e1d1dfccf0ca61ccf8b391bdd7a7` | `8a565ef5ede4eb782fc80a50754078557efbb086` |
| `owned_decoder/decode_owned_original.js` | 11971 | `fa7a46798006f5b27fc895a28e135715ccb6ae8f030d87458e29569e118e91eb` | `7cc5f8e48700a87c31c5aacc7ba6556a3bafd8d1` |
| `owned_decoder/binding_contract.json` | 9894 | `44a1dc7a35923d4ee83d1ac6e65ec78dc32788d6d5184ca7582a28e3e4275aa3` | `2ed73426c13e7ff75438887aeb76433562092f1e` |
| `require_actual_dependencies.py` | 16063 | `0fd80992048a88eb13d0b750aabdaecdf66528fc5096ed111a436efbbf18b7d6` | `dedfd41b1ddec777ad89571e46bbb8731c4c9760` |
| `derivation.json` | 7464 | `d7d7af1a2fb86e251004fda1b49dab82ec945aff15f51d0c8c603f7cfebd0171` | `870606e4fc579557186c6cd70c1e299bc44d5b73` |

## Scope and evidence

The source packet has 203 published blob paths: 164 local bodies plus 39 reused exact published checkout aliases. Its manifest declares 201 paths and excludes itself and the final review request. Thirteen additional evidence files make 216 new publication paths. The publication uses 191 unique blobs: 139 existing objects and 52 new objects (1,237,080 new raw bytes).

Eight program deltas derive directly from accepted 541787689f498659ccad891c61a189a95e0f5f2e: 43 literal operations and 62 substitutions. Forty-two changed or removed accepted parent bodies are preserved exactly. The new target is 19,540 bytes with SHA aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964, source commit 55fad87143d7cd0fe4d85c64d5f539a6b3f41c70 and Root API fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a.

The current checkout tree 03712ca326d699fe354f4c2f8b1d1116023fec7d has 60 existing payloads totaling 7,088,505 bytes. Only the Root API and accepted operations review bodies changed. The 34 imports, 35-module closure, four endpoints, 68 physical imported pairs, 90 prior protections, 91 compile protections and 60-second / 8-GiB / one-thread / stack-262144 / fatal-warning limits remain.

New author checks: 340/340 pass. New publication metadata checks: 227/227 pass. Two initial publication-plan review-origin paths were corrected from the exact accepted companion plan; both plan versions and the two-field correction receipt remain. No source file or author comparison was rerun for that metadata correction.

The closed failed original remains source 1bb6ea831ce05ef851d9ebc5e0ea54cb33118ece, run 51999622099, job 160776532621, COMPILER_ERROR at lines 145 and 310, one log / one decoder / zero archive and no object. Only its accepted repair-source metadata binding is copied. All actual identities for the new compile remain null.

## Independent handoff

PEER_REQUEST.json binds the exact published commit and both required new review statuses. The new independent operations and matching decoder source reviews and Root adoption are pending. The author slot is ready to pass to that reviewer. No duplicate author checks are needed. Postpublication receipts are saved locally under publication_0001 and explicitly listed for preservation with the subsequent review companion; they are not claimed to be already attached to the source commit.

Provider custody for this lane: 52 new blob writes, two tree writes (checkout plus publication), one commit write, and 25 retained successful source/metadata reads. No rate limit or ambiguous provider response occurred during this publication. Subject, decoder, producer, fixture, Lean, compiler, old validator, original intake, ref, main and workflow calls remain zero. P196 is UNRESOLVED.

The narrow author publication task is complete. Root requested that this slot return once the exact commit and readback are ready so independent source review can proceed.
