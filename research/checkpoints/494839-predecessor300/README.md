# CP300 — verified cap reductions; unpublished recovery

**P196 remains unresolved.** This checkpoint contains 15 accepted Lean modules, 59 clean theorem axiom audits, 和 18 original compiler records. Three rejected originals are preserved; their replacements are separate, changed sources. No accepted module, old finite classifier, or original compiler execution was replayed.

The mathematical context throughout is `W20ScalarT240.capsB width rows = true`, with `base = 0 ∨ base = 80 ∨ base = 160`. These hypotheses describe the W20 scalar cap model. No theorem in this checkpoint establishes that the actual reverse-and-add orbit starting at 196 enters this model.

## Publication state

The latest published parent is [CP299, commit 5e212ef80aad4977d4743aec875fe63d9d12898a](https://github.com/taco-jpg/p196-algorithm/tree/5e212ef80aad4977d4743aec875fe63d9d12898a/research/checkpoints/494839-predecessor299), on `research/494839-cp126-source-progress`.

CP300 is **frozen locally for Library recovery, not committed or pushed to GitHub**. The GitHub connector returned an actual REST403 API quota error. Direct Git with the configured trusted certificate bundle reached the server but lacked host credentials. No authentication or TLS protection was bypassed. `root/research/PUBLICATION_BLOCKER.json` preserves the observed blocker. Once the existing connection returns, publish this exact frozen payload as `research/checkpoints/494839-predecessor300`, parented to CP299; do not regenerate objects or compiler records.

Coordination remains [Issue505](https://github.com/taco-jpg/p196-algorithm/issues/505). Root comment8075880930 has a pending substantive update in this checkpoint. The update has not been posted during the quota outage.

## New global correlation

`Terminal56FifteenSeven.caps_phase57_phase61_correlation` proves, under only the original cap/base hypotheses,

\[
\bigl(Q_{57}[2],H_{57,3},Q_{61}[1]\bigr)
\in\{(5,1,8),(7,0,6)\}.
\]

Here `Q_s = rows.getD (base+s) []`, list indices are zero based, 和 `H_{s,k} = highCarryAt Q_s (scalarCarry (base+s)) k`. Every carry in the adapters is tied to its own actual row, phase, 和 cut. No independent neighboring carries are identified without a proved relation.

The phase57-five branch has a complete incoming profile: Q55 is `[7,6,7,9]` or `[7,6,7,14]`, its cuts3/4 equal1, Q56 begins `[14,12,15,9]`, H56,4=0, 和 H57,3=1. The new forward adapter removes the formerly explicit H57,3=1 premise by obtaining it from this incoming theorem. `Terminal57FiveGlobal.caps_phase57_five_values` then gives

\[
Q_{57}[3]\in\{10,11,13,15,17,18\},\quad
Q_{60}[3]\in\{8,9,17,18\},\quad
Q_{61}[2]\in\{11,12\}.
\]

Full correlated profiles, rather than only these projected covers, are retained in the source. The forward proof reuses the accepted `Terminal57NineOne` finite classifier through a proved shift relation. It introduces 16 exceptional implications 和 36 shift identities, not a replay of the old classifier.

The phase57-seven branch now has H57,3=0, Q61[1]=6, 和 Q61[2] in `{4,8,9}`. The previously unresolved phase56-fifteen/phase57-seven subcase is covered by the new `Terminal56FifteenSeven` adapter. Together with the already accepted phase56-six theorem, this proves the global disjunction above.

## Additional original-cap restrictions

### Phase56-six

`Terminal56SixFifthThreeActual` excludes the fifth entry3 from the phase56-six branch. The surviving fifth entries are `{6,7,12,15,16}`, 和 width≥6 is derived internally. The proof retains the same actual phase55 incoming profile. A hypothetical phase56 fifth3 would force phase55 fifth1, while the same shifted phase54 relation proves phase55 fifth≥2.

### Generic phase61 `[7,6,4]`

`Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile` proves H63,3=1 和 preserves the complete actual61→65 history. The allowed `(Q61[3],H61,4)` pairs are

```
(1,0), (1,1), (2,0), (3,0), (3,1), (4,0),
(5,1), (6,0), (6,1), (7,1), (8,0), (8,1).
```

H64,3=0 selects `(1,0),(1,1),(2,0),(5,1),(6,0),(6,1)`; H64,3=1 selects the other six pairs. An earlier uninvoked six-pair hand proposal is explicitly superseded: it confused H64,2 with H64,3. The accepted source retains both modes 和 includes the higher-cut example. No source or native result from that superseded proposal was accepted.

### Low11 / phase13-seven-eleven

Under the existing low11 entry hypotheses, Q13 fifth7/sixth11, 和 H13,6=1, the incoming adapter derives width≥9 without a new caller width assumption. It retains the same actual phase12 incoming relation 和 excludes the `(phase13 eighth12, H13,8=1)` case.

`Terminal13SevenElevenEighth.caps_low11_phase13_seven_eleven_high_eighth_cover` leaves exactly

\[
(Q_{13}[7],H_{13,8})\in\{(9,1),(10,1),(11,1),(12,0)\}.
\]

H17,6=0 corresponds to source eighth9 or12; H17,6=1 corresponds to10 or11. All incoming/outgoing profiles 和 actual phase13→17 rows remain available. These restrictions are conditional on that original low11 branch, not unconditional claims about every cap.

## Accepted source map

Every file below is included under `root/source/P196/W20ScalarT240/`. Exact source bytes, Git blob identities, native receipts, full stdout/stderr, raw object identities, 和 clean audit counts are recorded in `STATE.json`.

| Module | Accepted source Git blob | Audits |
|---|---|---:|
| Terminal57FiveHighAlgebra | 09950c743b679e94cfd1be22de7a9979ab9cfc15 | 2 |
| Terminal57FiveHighActual | d293d753816968f49798b2b2453dd83767513a28 | 2 |
| Terminal57FiveGlobalActual | 729fcb12ce60a08bc6f1ff4cd6a20a62b789cfc4 | 2 |
| Terminal56FifteenProfileAlgebra | 5de74eece1a88e6f6b47fb7d43efaa5a28bdd758 | 8 |
| Terminal56FifteenProfileActual | c6b687659194d5cb285960e8de021f4e4c3ff72f | 5 |
| Terminal56SixFifthThreeAlgebra | 677f24e9600fbc33e257e18971f8bf41f575adba | 4 |
| Terminal56SixFifthThreeActual | 8e8cd79eed1d54e611c022896cf5c5f55fcfaa8e | 5 |
| Terminal13SevenElevenIncomingAlgebra | 68b1c568cc5855ceef10627077003d0ea1221ec2 | 6 |
| Terminal13SevenElevenIncomingActual | 3c5a15e61fc1026455e3e58d00a760c353bf7c2b | 3 |
| Terminal13SevenElevenEighthAlgebra | f153d0b09cfaf1a0c06a94b2d5eaff68781fcccb | 3 |
| Terminal13SevenElevenEighthActual | dddd19ce3a94d3bd72c38950f006dffa01435569 | 3 |
| Terminal61SixFourFourthAlgebra | f3ad78849b1db0b6106d98c75699278492c13f71 | 4 |
| Terminal61SixFourFourthActual | be6af4c2c7028408c473e8328493cb2776587b01 | 4 |
| Terminal56FifteenSevenAlgebra | 41f6d729e250087bfb0bce5f2880ecf4636f4f5c | 5 |
| Terminal56FifteenSevenActual | 0970a1a01341707d8453d53e812ee4d3941e348e | 3 |

The 59 accepted audit outputs contain only the standard Lean axioms `propext`, `Classical.choice`, 和 `Quot.sound`, or an empty axiom set. No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `Lean.trustEval` occurs in an accepted audit. The compiler is the existing official Lean4.19.0 binary; its unchanged identity is in the original receipts. These audits certify the formal statements under their explicit hypotheses. They do not supply the still-missing orbit embedding.

## Rejected originals 和 repairs

1. Root FiveHigh Actual source `6cba5523706c50a88fe88e272f5163a00d753c8f` failed on an accidental result-list literal57 where17 was intended. The accepted `d293...` source changes exactly that literal. The rejected whole module is not accepted merely because its earlier profile theorem printed clean axioms.
2. Semantic FifthThree algebra source `49407c35e532d0f1e1236c84488da10925f2b823` exited with code−9 after17.182691 seconds, with empty stdout/stderr 和 no object. The observed event is a killed process; the precise cause was not established. Replacement `677f...` splits the same private finite statement into closed cells while preserving public statements.
3. Frontier Incoming algebra source `4e5839ecc9f84a5e16eddf2c7550fa9c294d47de` failed in the final normalization proof. Replacement `68b1...` rewrites the exact carry value before two closed cases; the other statements/proofs are preserved. Earlier clean prints in the rejected module do not make that whole module accepted.

Queue01 和 Queue06 storage guards stopped before their intended native dispatches. Later queue guards dispatched those still-uninvoked subjects once. The guards, original logs, 和 repair comparison packets are retained.

## Exact recovery 和 continuation

`raw_objects/MANIFEST.json` describes the accepted original `.olean` objects. Reassemble each object's ordered text chunks, base64-decode, zlib-decompress, 和 verify `raw_sha256`/`raw_bytes` before installation. These are copies of accepted originals; the export invoked no compiler. Parent dependencies are already retained in CP299 和 its checkpoint ancestry. Use their exact objects 和 the same Lean4.19.0 runtime. Do not invoke accepted modules to regenerate them.

`ARTIFACTS.json` records each frozen payload file's exact UTF-8 bytes, SHA256, 和 Git blob identity. `STATE.json` contains the measured native state. The archive also carries the publication payload/metadata so a subsequent execution can publish the identical files after the Git connection recovers.

`root/research/next301/` is a deliberately incomplete, excluded-build snapshot of the next mathematical obligation: rule out the generic actual prefix Q61=`[7,8,12,18]` by propagating the same four actual cut4 carries through phase65. A corrected new finite statement gives Q65.take2=`[5,18]`, contradicting the accepted phase65 source domain `{13,15,17}`. At snapshot capture its algebra source had not been compiled; its Actual source contained only adapter helpers. Subsequent original verification belongs to CP301 和 is deliberately excluded from this frozen CP300 record. The proposed theorem is **not recorded as an established result in CP300**.

This continuation revives an unfinished, never-invoked generic cascade from a retired phase57-one draft. The retired draft had an incorrect phase64 third value. Its exact source 和 retirement record are preserved under `next301/research/`; the current corrected cascade uses phase63 third13 和 phase64 third8. Do not invoke the retired source or assume its proposed certificate.

Remaining overall obligations are Ordinary196 Entry, OriginalN12, complete W20 cap closure, 和 an early-source→same-baseQ76 bridge. Checkpointing does not resolve them. Native ownership remains Root only, sequential; Frontier continues the low13 ninth/tenth-column join, Semantic the original phase57-seven/fourth7 continuation, 和 Runtime the remaining phase56-fifteen branches.

The large storage-relocation records are byte-for-byte preservation evidence, not mathematical results. Official runtime files, modes, 和 symlink targets were verified before/after relocation; the old runtime path remains an exact symlink. No native module was rerun for that relocation.
