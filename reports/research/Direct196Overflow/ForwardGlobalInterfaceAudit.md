# Direct196 forward/global interface audit

Status: read-only semantic/reuse audit. No new Lean theorem, closure, trajectory search, build, replay, or ref mutation. P196 remains unresolved.

## Source pins 和 ownership

SharedFiveCycle source blob `9a017deb117a957a6f4d6ca32eede808b4b64db8`; witness blob `9c80e675a7c45e421742b036b3cc7329e57758d3`. Independent review JSON: `fcaca3edbf5c23cf1acb371974e0e73a38f2ca0e`; reproducible checker: `3bb79462a8ade8549e971fae3fc3d9c07a5e345b`.

The review checked all332 supplied part-edge occurrences, representing578 edges after expanding the four entries 和 cycle;318 labelled edges are distinct. The entry lengths are121,121,144,144. All reach `[2,10,14,11,0]`; the checked cycle has48 edges. Every packed array, word, inlet, forward-prefix equation 和 join matches the supplied source/witness. `long_paths` proves finite `BackPath (LongEdge 5)` witnesses, without a whole-number realization or coherent centre.

Issue481 was read through page7 comment8028065296. The actual196 direct lane remains e764-owned. Cap_return owns the exact saved-path FwdW3 membership diagnostic; this audit did not repeat it. Cap_return reports all759 width4/5 row occurrences pass the existing fset lookup; its small Lean membership checks remain separately pending.

## Actual196 observation packet: exact acceptance distinction

Publication commit `a3142f0c8d4b6c71052fbe5fbf3c3313e508e967` contains two reports with different scopes:

- `reports/research/Actual196ObservationObstructions/verification.json` records source `64ae54a78acabf5f8303ffe3d33436095240034c`: PASS16 modules/50 endpoints,16 accepted unchanged official replay keys,0 fresh replays.
- `maintenance_verification.json` records source `0586b8b28fb08108e1b07e26961e4439ff15c73e`: PASS0 requested modules/0 endpoints. This metadata-only maintenance receipt is not a fresh verification of the16 sources.

The packet comprises15 observation modules/46 empty-axiom endpoints, plus separate SeedPrefix1/4. Five substantive observation source byte hashes were matched against BOTH reports. SeedPrefix does not prove actual196 membership in its constructed family.

| Source under lean/P196 | Exact blob | Relevant endpoint/scope |
| --- | --- | --- |
| Orbit196N228Separation/PrefixPalindromeObstruction.lean | eb64df661599f406a940e4cd539371ddc24a577a | `no_exterior11_orbit_valid_palindrome_classifier`: actual105 collides with a different palindrome in width, ordered exterior11 blocks 和 mod99 |
| Orbit196N228Separation/PrefixPalindromeMassObstruction.lean | 5d1a4b13410f8f9c18980eb01710bf5d45018033 | `no_exterior11_mass_nonpalindrome_invariant`: the collision persists with exact digit sum281 |
| Orbit196N228Separation/PrefixPredecessorObstruction.lean | 7732d48ec4ac1f1b210ee2a4f111c11fc2d28f82 | `no_exterior11_mass_next_nonpalindrome_invariant`: actual602 collides with a different next-palindrome predecessor |
| Orbit196N228Separation/ClockedObservationObstruction.lean | ae7e1fe6f26551e23f819e11c93e643bfc2d5dc3 | `no_time_exterior11_mass_next_palindrome_classifier`: soundness still quantifies over every integer at every time |
| Orbit196ParikhSeparation/Obstruction.lean | 8b0be13066f9978f59a6af8e631a9e355e6160d2 | `no_clocked_parikh_next_safety_invariant`: exact full digit/pair counts, parity counts, centre, width, exterior digits 和 mod99 do not support the stated globally closed safety invariant |

These are method obstructions, not positive new orbit invariants. The actual602 comparison has ALL paired coefficients at most9, by `predecessor602_paired_coefficients_le_nine`; its last palindrome step therefore belongs to the nonoverflow branch. Consequently that theorem does not refute an overflow-only safety predicate.

The Parikh collision has different ordered folded words: actual10 has `[2,15,3,2]`, comparison11287111 has `[2,2,3,15]`. Thus the stated theorem does not rule out a refinement retaining ordered pair information. None of the reviewed statements rules out coherent-history refinements. Conversely, they provide no theorem that eliminates either current overflow-surviving q4 pattern.

## Existing forward/backward interfaces

At source `06ebf9c387c0c71ac33a5d7c49fdb4e84428be3c`:

- `P196.Agent124ForwardInvariant.A124W3Final`, namespace `Agent124.FwdW3`, exports `closed` 和 `init`.
- `P196.Agent124ForwardInvariant.Agent124Forward`, `Agent124.Forward.invariant`, propagates the saved4194-state membership along the actual pair orbit.
- Accepted `Direct196Overflow.ForwardPrefix.late_prefix_mem` already binds that invariant to canonical digits of actual196 at time at least100.
- `P196.Sprint.Agent02.W3Final`, `Sprint.Agent02.W3.forward_optimal` 和 `no_rank_on_fset`, already exclude improvement by another width3 closed set or an unrestricted width3 inverse rank.
- `P196.Sprint.Agent02.Long196`, `Sprint.Agent02.rank_long`, proves an actual long-trajectory rank bound with `RowsClosed k R` 和 no `ShortClosed` premise. Its existing consumer starts at time50/width24; it does not filter predecessors by FwdW3.

No FwdW3-filtered rank API was found in these source statements or targeted repository searches. This is a bounded prior-art finding, not an exhaustive absence theorem.

A possible guarded rank would restrict predecessor closure to words whose first3 coefficients lie in fset. Cap_return's saved-word result shows that this exact guard retains the supplied width4/5 entry cycles. Therefore those witnesses remain an obstruction to such a rank as well. No filtered closure was launched.

The fset source bytes matched G3's inventory: Tree blob `46db660016cf59b08212b170d08a1fcf6f1dd273`, Data000 `e67df34f67fd8800f7549e0733b242be34324fb2`, Data001 `e8fc3151f65252daa0b29411f66444c55aeef128`. All15 internal tree keys must be retained alongside the leaf keys. The existing `wordCode` starts at1 和 folds left by `c ↦ 19*c+digit`.

## Global constraints already available for direct reuse

All following statements are in `P196/Foundations/LychrelDigitSums.lean`, blob `8a865176625283648a8a20dd2411ed77670eb0a2`, SHA256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`, matched to G3's source inventory.

1. `AstraModular.step_mod99`: for actual canonical width L, the successor residue is multiplied by11 when L is even, by2 when L is odd. `orbit_mod11_eq_zero_of_six_le` supplies eventual divisibility11.
2. `AstraModular.even_width_palindromic_overflow_dvd121`: an actual overflow-palindrome step from even input width forces121 to divide the successor. `even_width_overflow_not_palindrome_of_not_dvd121` is the ready exclusion consumer.
3. `DecimalMass.digitSum_step_balance`: exact full carry count C satisfies `D(next)+9*C=2*D(source)`. `palindrome_step_digitSum` forces either doubling or the overflow ratio `11*D(next)=4*D(source)`.
4. `FoldedDecimal.even_folded_trace_sound` 和 `odd_folded_trace_sound`: the complete low/high carry scans become the actual carries when their correct centre condition is supplied.
5. `CarryHistory.twelve_carry_words_determine_pair_sums`: twelve COMPLETE consecutive carry words of two actual admissible trajectories with the same initial width determine their initial pair word. This hypothesis is not supplied by a sequence of five-cell prefixes with independently chosen inlets.

These are necessary arithmetic or coherence constraints. No reviewed theorem proves that either surviving q4 pattern violates them along actual196.

The most concrete missing interface is whole-word carry coherence: a candidate inverse family must supply the shared centre conditions 和 actual inner carries for the SAME admissible words at every time. The saved prefix cycles supply only per-edge existential inner ports. Existing folded-trace soundness should be consumed if such data are obtained; its proof should not be duplicated.

Residue/mass-only substitutes have existing limits. `P196.Agent51.overflow_saturation` realizes every sourceS residue0..8 with sourceR0 at every width at least18 while the actual successor is palindromic. `ModularAutonomy.eventual_step_residue_determinism_iff` says the stated residue-plus-width autonomous model works exactly for moduli dividing99. In particular, the useful121 necessary condition is not an autonomous mod121 orbit invariant without extra state.

No ready accepted global constraint found here closes the two surviving branches. A new argument must retain information beyond the saved width3 membership, and beyond the already obstructed observation summaries. This audit supplies reuse contracts 和 explicit scope limits; it does not assert a new exclusion.
