# Global phase45 domain from retained original cap theorems

## Result and exact scope

The new source `Terminal45GlobalDomain.lean` defines `globalDomain45` by filtering the already retained `Terminal53.terminalDomain 45` to remove exactly `[4,5,10,9]`. The original table contains 97 distinct four-prefixes; the filtered table contains 96. The list order is preserved.

The new actual-row endpoint is:

```lean
theorem caps_phase45_global_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+45) []).take 4 ∈ globalDomain45
```

Its complete premise block is the original cap and one of the three original offsets. It does not add a width, N12, phase27, phase36, or arbitrary carry premise. The subject is source-complete and NOT_INVOKED. No new object or observed axiom result exists.

## Reused implications

1. `Terminal53Caps.caps_offset_terminal_profile` applies to the same `width`, `rows`, cap proof, offset and offset proof. Specializing its phase argument to 45 yields the same actual four-prefix in the retained terminal domain. The retained definition `profileWidth` evaluates to 4 at phase45.
2. `Terminal45TenNineCut.caps_phase45_ten_nine_impossible` has the same original cap/offset premises plus equality of that actual phase45 four-prefix to `[4,5,10,9]`. Its official original compilation and printed axiom audit are retained in restoration `378951775c31f2a0b0ab11a6e15dea3a4af7fba5`. The new proof reuses this theorem without recompiling it.
3. List-filter membership packages the retained-domain membership and the exact exclusion. A separate source-level kernel decision theorem states the length96 identity; it has not been invoked.

These are direct theorem compositions. The source introduces no transition enumeration, no replacement of an actual carry, and no assumption that a computational backward survivor list is exhaustive.

## Audited global and conditional interfaces

The complete contract audit records 55 public theorem contracts from 24 retained source files, with each whole source pin, full theorem type and complete declaration fingerprint.

The unconditional `Terminal53Caps` endpoint supplies the initial phase45 domain. The older `PrefixWindowCaps` phase45 membership/triple interfaces require width4 explicitly and do not provide another direct row deletion. The global `OuterSecond53` and head-domain restrictions are already incorporated by the terminal-domain construction.

The official `Terminal45TwelveFourteenCut` theorem keeps the row `[4,5,12,14]`: under that row it restricts phase49 to `[10,8,8]` or `[10,8,9]` and excludes phase53 third coefficient6. It is a later-row correlation, not a contradiction of the phase45 row. The filtered domain therefore retains `[4,5,12,14]`.

The `Terminal48Back` family contains unconditional later-row exclusions and conditional predecessor refinements. The global TenNine theorem already consumes its `[7,3,5,1]` phase48 exclusion. The remaining inspected later-row APIs do not directly state another phase45 four-prefix deletion. Obtaining further deletions from those constraints would require a separately justified same-row pullback; this packet makes no optimality claim about that possible future work.

`Terminal20TwelvePhase45Survivor` retains its original N12 and phase36 fifth15 premises. `Terminal37N12FifteenTerminalProfile` retains either its explicit phase37 seed or its original N12 premise block. Neither has been generalized to all caps.

## Identities, evidence and limits

The direct import is the unchanged `Terminal45TenNineCut` module. Its exact recorded dependency cone has 53 original modules, all present in the current restoration metadata; with the new source this is a 54-module graph. Existing original source/object qualifications and transport metadata are preserved as metadata only. No object bytes or archives were read.

The 194 static author checks compare full source identities, all new declaration bodies/types, five complete called APIs/definitions, all 55 audited types, the exact existing table and filter, and the original import graph. The initial static comparator was corrected for JSON object-key ordering; both the prior utility and its exact correction explanation are retained. No Lean proof was invoked by these checks.

The distinct scope was announced at:
https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8090005454

The external phase53 census and root's original phase22 continuation remain separate. No accepted proof, original intake, or model transition was repeated.
