# Common2 recovered exact-byte delta review

Status: PASS_SOURCE_ONLY_RETRY_DELTA. No static launch blocker identified.

This is a newly authored review after workspace recovery. The original review_delta.md prose recorded under SHA256 93518c093c553d153bfdd66b1cbd6f1560abb27f5fc3ab76acb5fd48f3de708a and source-repair review prose recorded under SHA256 f38d79a96995480f0c68c0ae3d858590b2db53d2efb3398db22caeb0c03db36b were not recovered. This file does not reproduce either old review hash. Its conclusions follow a new read-only comparison of the recovered exact bytes.

## Exact reviewed bindings

| Item | Common1 SHA256 | Common2 SHA256 |
| --- | --- | --- |
| CommonExitWord.lean | 75d896e792603d0b803ee1ba04dc5795c4d8f1bfa81b98bad1f96f905741ea0f | 5a0252a4e2aa693cd302f3c2d9a9722974fa69f49a43eed87d71ab5053c12217 |
| input-manifest.json | 751ac352b277448401fe45bc3f7e8c1a43647ccb18221febc02aa43a21ad35aa | ad02d98733b34e21b3a85e266c1c33eea84e47da552afb24301c0cd1afd5235f |
| hosted workflow | d94e40ea8c6b0f709a37fe93334762b9429439c24d38c3851297ee7c2dd5c9d1 | 4d7f64223955ebb03fb577114fb1d8864c5244c744ae89e498d0e8adc38799e8 |

Publication parent remains the intended failed-attempt commit 8a4b8e51b7976ab96b720eb16feac1206ed3d11a. The repaired source is exactly 5937 bytes.

## Source repair

The recovered actual Common1 job log contains the two compiler failures at 110:41 and 116:6: global rewriting of k also altered the right exponent, while the inferred congrArg equality retained its lambda application when rw searched for the literal prefix. The actual failed canonical report hashes to 207e4ae255c9ae22c9f9bc21c1c76412ac21573652f425f3476d4f57d1e23d6d. The recovered job log hashes to 5a9f30785799c6c0877e990a5f19c57bcc7e784c23639fe82b2a12d25b87f45f.

The complete source delta is limited to two proof fragments. A calc step uses congrArg for the left exponent equality, so the following Nat.pow_add rewrite leaves the intended right exponent fixed. The prefix congrArg result now has the explicit reduced equality type before rw. Both edits address the observed error shapes. All four public theorem statements are byte-identical. Imports, private helper bodies, the first two public proof bodies, the wrapper, guards, widths, quotient values, and public names are unchanged. This static assessment does not assert successful compilation of the repaired source.

## Packet comparison

Both recovered payloads contain the same 20 file paths. All Common1 payload files match its recovered preparation inventory. Exactly three payload files differ: the source, manifest, and workflow listed above. The other 17 payload files, including both intake helpers, donor descriptors, all registries, accepted sources, and reports, are byte-identical.

The two 62-entry input manifests differ only in the repaired source size/hash and publication_parent. The workflow differs only in its expected manifest hash literal. Every manifest-bound file present in the recovered payload was size/hash checked. This comparison does not claim an independent recovery or rehash of all 62 external input files.

The requested scope remains 8 selected modules, 47 endpoint audits, 7 accepted selected modules reused, and 1 requested fresh replay. The 38 original-import plus 7 accepted-module donor bindings remain unchanged, for 45 accepted prerequisites. No new dependency, runtime, resource-cap, intake, postcheck, verifier, cache-save, or main-write policy change is introduced by this retry. The source remains pending actual hosted verification; no new acceptance key or proof receipt is asserted here.

Local Lean/compiler/checker/verifier processes started: 0. External mutations: 0. This review writes only this new review artifact.
