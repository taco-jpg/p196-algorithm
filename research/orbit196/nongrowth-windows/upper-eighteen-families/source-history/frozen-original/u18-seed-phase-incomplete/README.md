# Explicit U18 seed phase arithmetic: incomplete Foundation-only extension

## Status and original execution

This is unaccepted Lean source, preserved with the actual original first-attempt files. The first compile of source `6e7067589035f7f63fed9aa3f6c048c4804ab606` / SHA256 `22ee77ee4e52b7cee97916d35b342fb30b613f633c5063d3017e4554f9f4ee13` ended in a wall timeout after210.02037572099994 seconds. Recorded child user/system CPU was142.301167/10.085391 seconds, with maximum resident memory475692KiB. No object was emitted and the original compiler log is empty.

The original complete source, runner, started record, terminal JSON and empty log are preserved under `attempts/phase01_wall_timeout`. The unchanged five-endpoint audit is at `U18SeedDigitsAudit.lean.in`. These are the actual local files read from the author's frozen attempt directory, not reconstructed tool-output receipts.

The diagnostic revision `e97be5f2ee0c93763a7444c21ebf0b72251c47cc` adds declaration markers and changes the heartbeat limit to200000. Its five public signatures are byte-identical to the original. It was not run at the owner's handoff; this checkpoint reports no diagnostic compile, object, replay or audit outcome. Later results must be preserved additively.

## Proposed mathematical scope

The decimal seed remains the explicit digit-function value of `1499 ++ 8^(n+7) ++ 7^(n+7) ++ 5300`. The Foundation-only source proposes:

1. `canonical_seed`: the exact digit function is a canonical decimal representation.
2. `seed_positive`: the represented natural number is positive.
3. `seed_mod99`: for every r:Nat, `seed (2*r) % 99 = (55+66*r)%99`.
4. `seed_phase_matches196`: for every r:Nat, that seed has the same residue modulo99 as `orbit 196 (38+8*r)`.
5. `all_orbit_phases_match196`: for every r,t:Nat, `orbit (seed (2*r)) t %99 = orbit 196 (38+8*r+t)%99`.

These are proposed statements, not established theorems from this failed compile. Even if accepted, matching a residue would not establish actual196 orbit membership, matching widths, arbitrary-depth ancestry or a P196 verdict. The accepted arbitrary-width U18 family at83253aed remains unchanged; this source does not rerun it and cannot upgrade the earlier explicit-seed extension's verification status.

## Dependencies and resumption

The only imported module is the already accepted `P196.Foundations.LychrelDigitSums`. Its original source Git blob is `8a865176625283648a8a20dd2411ed77670eb0a2`, source SHA256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`; its original object is Git blob `63f80c5d3211e3835241337b7622593246519fb3`,13922984 bytes, SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The author has restored that exact pair. No provider recompile or replay is requested or performed by this publication.

The frozen runner documents the exact original invocation,180-second CPU bound,210-second wall bound and8GiB address-space bound. Resume in a separate module root with the pinned Lean4.19.0 runtime, the accepted Foundation pair and a fresh scoped native reservation. Compile only the new diagnostic module, preserve actual failures, then replay only its exact emitted object and run the unchanged literal full five-contract/axiom audit. The audit has not passed yet.

## Publication boundary

All Lean files are research assets ending in `.lean.in`; none enters the verified source tree. Publisher630 performed source/receipt custody and literal public-contract comparison only, with zero native calls. The existing PR520 lane is updated additively with an expected-parent nonforce guard. No main ref, toolchain, provider, verifier, catalog or active-source changes are made; whole-repository publication gates and canonical integration remain separate.
