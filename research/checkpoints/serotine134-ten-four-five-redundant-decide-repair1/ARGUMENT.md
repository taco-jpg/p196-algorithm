# TenFourFive measured redundant-tactic repair

## Exact change

This successor removes only the four standalone `decide` lines at baseline source lines234,249,254 and259. All four occur in the private `growing_ten_four_five` proof, immediately after `rw [hp1,hl1]` or `rw [hp2,hl2]`. Root reported four `no goals to be solved` errors from the strict compile in original run52015548580/job160827629058. Those rewrites had already closed the corresponding arithmetic goals.

The current source is17524 bytes, exactly50 bytes shorter than paired baselineba06d35439e541c9f93c1344960830221da1a52b. The audit remains2916 bytes. Four complete contextual frames reconstruct the new source; their reverse order reconstructs every old source byte. The original source and all measured line identities are preserved in REPAIR_DELTA.json.

## Preserved interface and proof scope

All17 declaration headers are byte-identical, as are the other16 complete declarations and the entire public theorem proof. The full13-caller public statement is raw2368/trim2362 bytes and remains literally identical to its imported audit. No premise, branch, witness, width, carry cut, option, import, linter setting or public conclusion changes.

The previous genuine source/API reviewe188bd323d39250d8416d5866d39039ff9ea6f1d remains the mathematical baseline. The current author checks verify exact source delta and API preservation; they do not rerun old scalar diagnostics, accepted proofs or native compilation.

## Verification boundary

The current pure-JS checker passes79 checks and reproduces exactly from serialized inputs. An initial checker expected the unchanged direct audit application on one physical line; the corrected check recognizes its existing line break through exact whitespace-normalized application matching. The initial78-pass/1-fail result and complete checker-only inverse are preserved in CHECKER_CORRECTION.json. No candidate source change resulted from that checker correction.

This repair remains source-only and native-pending. It fixes the four measured redundant tactic lines and makes no claim that later native stages have passed. All original endpoint, binary, production, validator, native and ref actions remain zero in this lane.

## Saved measured evidence

The original failure is now bound to immutable cc911f8b4490357a76a03e6634c2b5cc1370e597, under the native gate's evidence/run-52015548580-1. Complete LEAN_ERRORS.txt and ORIGINAL_RESULT.json were read as saved UTF-8 text. All four exact lines and columns match the deleted tactics. The stage records bind the failing source SHA to the actual ba06 source before and after compilation, keep all three object entries null, and retain the zero-accepted/failed-Ten/two-unattempted partition. The original75-pass parser result is attributed, not rerun. Thirty-three current pure-JS checks authenticate these saved bindings. The failed-stage sorryAx diagnostic is preserved without treating it as acceptance.
