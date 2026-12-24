# ACCEPTED: original X07 four-step families, exact growth, A time-eight obstruction

This is a scoped Lean acceptance, not a full-repository canonical gate or a resolution of P196.

Accepted module: P196.X07FourStep.Complete. Source SHA25632a9d19b2883ff54708dbe44e39763020e045861bfd5c20b364557080a71dfb6; exact replayed object SHA25649de72310c4f28401fa16677194206aefc665b45a90be7e5d13bd78a92199ddc (1932440 bytes). Forty-five public declarations include34 audited public theorems.

## Established statements

For every m>=0, the original signed-quadrant family sources from reports/AgentX07FourStepBridges.md satisfy ordinary decimal reverse-add identities:

A: h=9+10*m; S^4((10^h-1)*originalQuotient false m)=(10^(h+1)-1)*(71*10^(h-1)-6).
B: h=13+22*m; S^4((10^h-1)*originalQuotient true m)=(10^(h+1)-1)*(221*10^(h-2)-12).

Public endpoints X07FourStep.familyA_four_additions 和 familyB_four_additions prove those exact identities. original_all_nonpal excludes palindromes at every time0..4; original_guard 和 original_endpoint_guard certify the original guarded input/output inequalities 和 residue. original_orbit_digit_length proves length(S^t(N))=2*h+(t+1)/2 for0<=t<=4 (natural division). original_growth_clock_1010 establishes successive physical growth1,0,1,0.

For A, familyA_all_nonpal_through_eight excludes palindromes at every time0..8. familyA_eight_additions_no_larger_repunit proves S^8(originalSource false m) != (10^k-1)*q for every k>10+10*m 和 q>0. This composes the original source bridge with the accepted arbitrary-exponent endpoint rigidity; no bound, constant-offset assumption, or target-guard premise is silently imposed on k or q.

These results verify the actual original families. They do not establish indefinite iteration, a first-return minimality theorem, or an infinite palindrome-free orbit. The separate original time-three source checkpointc3f62290063af227cc08622c2049f565f1135b6b remains uncompiled.

## Actual gate evidence

The sole target ran under real Serotine native008/fence1, using the byte-identical persistent Lean4.19.0 compiler/checker. Ten previously accepted new module source/object pairs were reused. No old accepted theorem was independently re-proved.

Compile: strict -j1 -DElab.async=false -DwarningAsError=true, exit0,5.495129068s, started2026-12-24T19:02:41.660570Z.
Official same-object lean4checker replay: exit0,1.222505092s, started19:02:47.158758Z.
Imported34-theorem axiom audit: exit0,1.069033589s, started19:02:48.383687Z. Every inventory contains only propext, Classical.choice, Quot.sound, or a subset. No sorry/admit/custom axiom/native_decide was accepted.

Each exact command, UTC timestamps, caps, exit, raw log, source/object hash is retained in gates/P196.X07FourStep.Complete.32a9d19b2883.attempt001.json. Peak completed-child RSS518704KiB is cumulative over the runner's three sequential stages, not a separate per-stage peak claim.

The first source d748c472 compile genuinely failed after9.001s. It is preserved with its actual log/receipt. Its single error location repeated over16 finite cases: kernel decide saw a free counter in the discarded first component of an unreduced pair. The only repair was the13-byte line `  dsimp only` after `rw [hnorm]`. Independent exact-diff review951319a7f99d2d38fd32c0a7d9796fbcbcf9f3c30665733a2cf70049523bc9ed verifies all statements unchanged 和 exact six-component regrouping. Generated sorryAx appearances in that failed compiler log are failure evidence, never accepted proof dependencies. Independent acceptance reviewb7dcd346cf51ed66117e85c605d9783cf2da208ba20a9580027cc6c7cd68e4a3 confirms source/object/log/audit binding without rerunning a native stage.

## Recovery

The archive includes actual current sources, the exact accepted object, all failed/successful new-gate attempts, exact runner, source-grouping reviews, 和 manifest. Sources have .lean.txt suffixes to avoid implicit activation. Restore Complete.lean/Complete.olean to lean/P196/X07FourStep/ with all inherited accepted dependencies from8437ea20e44a5092a17f5a9c477f2f0fff3ccaac. The old manifest at74f9dbd4 pins the failed source; use this accepted manifest for current bytes. Reuse this successful object/receipt; do not repeat the gate without a concrete new risk or canonical integration requirement.

No main/ref or registry changed. Native009 belongs to researcher2 after this actual008 result. Original first-positive-time-four minimality source work continues separately.
