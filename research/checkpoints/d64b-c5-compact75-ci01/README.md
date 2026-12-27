# Compact Phase75: inert portable check

This case proposes one sequential run of three new Lean modules: the isolated generic Phase75 kernel, Compact0, and unconditional Compact75. Their exact SOURCE/API peer is cf10e3a277e14abb97e1537fcf527e7793dd9f01; its 944 independent source checks passed. These three modules remain uncompiled.

The sole ancestry parent is d477ebec3a87db526c2102b8baf0ee775c6fb9f4, the partial C5 CI06 candidate. That run checked Boundary37, Phase1 and Phase0, then stopped when the old monolithic Phase75 reached its 1200-second wall limit. Its 108 result rows include that failed attempt. This adapter reuses exactly 107 successful objects in 54 already retained packs: the earlier 104-object baseline plus those three successes. Failed Phase75 and unattempted Phase74/73/72 receive no cache identity.

The full inventory contains 110 sources. The selected graph has 109 sources: 106 known-success dependencies and three new modules. Boundary37 is the single extra cache-only module and is never rebuilt. The preflight separately validates the three successful CI06 rows and saved clean audits, the exact 104 older rows, and the original failed record. It never treats the partial run as wholly successful.

Each fresh module has one compiler call with an 8 GiB address-space cap, 1200 CPU seconds, 1200 wall seconds and one thread. The workflow compiler step retains its 145-minute limit and the whole job retains 175 minutes. These are separate limits. The runner stops at the first failed execution or audit. A fresh parent must pass before its child runs. There are no dependency rebuilds, retries or fallback invocations.

Nine public axiom audits, three completion markers and two original-Q endpoints are expected. The compact representation preserves the full old facts; no runtime-cost improvement is claimed.

Full source, controls, dispatch records, raw results, full raw logs and partial successful objects are preserved by the existing collector, immutable Git-blob publisher and always-upload artifact step. The publication token is confined to the evidence step, whose code has no ref update.

All pack bodies already exist under exact Root retention authority. This preparation performs no pack retrieval or decompression, compiler, finite evaluator, host probe, original evidence request or ref action. Root owns independent runtime review, the concrete candidate, release, fresh guards and one activation. The executable root_ci_release.json is absent until that binding.
