# Terminal32FourFifteenBound: actual-run proof repair

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

The original source `02d2118aeb7782a69a3f8bca12c28eaa4192e298` failed in run `51724162737`, attempt 1, at original workflow source `829fbd3a663caefb658d401fcd818ad5f5025c69`. The complete official job log is retained as `ORIGINAL_JOB.log`. It contains four target error instances at three proof locations: arithmetic goals at 163:18 and 163:27, then list-rewrite failures at 347:8 and 356:8. The original prebuild failed and canonical verification was not invoked.

The replacement `245bcc02bc8322833c769ff59f8aad629cd1d775` changes exactly three proof spans. The equality-17 branch explicitly splits the same bounded quotient `(w+c)/10` into 0 or 1, simplifies that equality in the existing coordinate equation, and derives `w=9` and `c=1` from the resulting facts. This matches the normalization pattern used by the ThirdNine equality-14 repair that the same official log records as built. Each of the two actual-row list projections now has an explicit beta-reduced `change` before the existing `getD` and `take` rewrites.

The exact forward and inverse substitutions recover both complete source byte strings. All 17 theorem signatures, both public endpoints, imports, options, axiom-print commands and source text outside those three spans remain exact. The rows, offsets, actual carries and conclusions are preserved.

`REPAIR_MAP.json` records the exact old/new sources, full proof spans, byte offsets, diagnostic sites and integrity hashes. The original failed source remains `ORIGINAL_SOURCE.lean.txt`; the candidate remains excluded text until the owner stages a reviewed retry. Runtime owns original artifact, per-target stream and resource retention. No compiler, checker, replay, census, fixture, cache, ledger or ref operation was performed for this repair.

Independent review `e006a2d0d228d7d50d549d6b4aee1abb32069ee5` checks the exact replacement against all four actual errors. The original full stdout, stderr, prebuild receipt and resource receipt are bound in the final map. The resource receipt records 6.1682786650000025 seconds for the failed native compile, independently of the 6.241592140999984-second build-wrapper capture. Canonical verification did not start, the driver did not modify the ledger, and the monitor recorded no violations. These are original failed-attempt observations, not replacement verification.

<!-- w20-priority8:start -->

## Changed-only canonical verification

Verification: source 6fe260a3375f9766a7a21df4e54a746367be6464 against actual accepted31 publication a4346bb7b3718a2546802d248b5a3703a26b4b3a passed the unchanged verifier for8 new modules,8 groups and11 endpoints. All8 received first official replay after two dependency-ordered prebuilds with complete compiler output. Six genuine previously compiled but unreplayed objects were restored byte-for-byte; their original compilation costs were carried into the first official replay. All143 genuine foundation objects and106 prior selected keys remained unchanged, with zero new foundation compiler/checker invocations. The exact original6,591-entry saved ledger was preserved and8 official keys were added. The seven documented peer ledger absences retain their original receipt-authenticated object provenance. Historical object-bound costs and unknown earlier-cost qualifications remain explicit. The original eight source versions are retained;49 independently reviewed proof-local spans are bound separately without changing the registered statements or endpoints. The earlier two repairs, FourFifteen repair, and final FifthBound repair are bound as sequential proof-only overlays; all original failed-attempt costs remain separate. The new modules satisfy the unchanged6GiB/1200-second resource contract. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Priority8A36/verification.json) | [Source manifest](research/W20Priority8A36/source_manifest.json) | [Object and resource binding](research/W20Priority8A36/cache-binding.json)

<!-- w20-priority8:end -->
