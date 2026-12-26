# Family source repair after original run 51886870145

**Status: SOURCE_ONLY_NATIVE_PENDING.** This checkpoint repairs the two source sites reported by the original changed-source run. It contains no new native result 和 no accepted family object. Original decimal196 remains unresolved.

## Exact measured boundary

Original run 51886870145/job160418982033, head 4e0fbe984cbf14b9c1417f678fca74e0d5e1bb56, accepted the full FiniteSeparatedCopy endpoint. Its strict compilation, official same-object replay 和 complete imported audit passed. The accepted object has 659896 bytes 和 SHA256 aba5727beacb6d1ccab140b9366dea53e3f252fffcd09f80425993932153acd8. Root owns original-byte custody; this source task does not rerun the accepted module.

The next module, SevenAncestorUnboundedCentralFamily, failed at the unavailable Nat.pow_mod invocation 和 at the public declaration with kernel deep recursion. No family object was accepted. The self-referential failed axiom output is not proof evidence. The authoritative partial acceptance 和 diagnostic are at commit e57ed4fb8b7d182c15f07619d53c283efc626ae6, under research/checkpoints/serotine95-head749-filter-arithmetic3-gate/evidence/run-51886870145-1. SOURCE_DELTA.json binds both complete files by byte length, Git blob 和 SHA256. The original terminal was not fetched again.

## Modulo proof

The private statement remains `10 ^ a % 9 = 1`. Induction on a supplies the proof using Nat.pow_succ 和 Nat.mul_mod, both already used elsewhere in the original source. At a=0 the remainder is 1. At a+1 the product remainder becomes `((10^a %9) * (10%9)) %9`; the induction hypothesis leaves 1. No import or option changes.

## Proof boundaries for the complete family statement

The public theorem retains exactly its original binder B, two existential functions D/K 和 fourteen conjunction fields. Its proof is now the application `family_seed_window B`. The private wrapper itself has exactly the same complete type, so no family assumptions are introduced.

Six private theorems separate the existing argument into kernel-checkable declarations:

1. `initial_canonical_history` uses the accepted seed's canonical representation 和 column identity with `OverflowCarryNormalization.iterPairs_representation`. It selects one canonical digit function at each time 和 returns both canonicality 和 equality of every bounded column. Classical choice was already present in the original proof.
2. `represented_central_history` applies the unchanged `central_family_history` with arbitrary n, d, W 和 Q. It composes the lower columns with their Q representation. Every upper cut is transported with `FoldedDecimal.carry_congr_upto` at W t-j, using `Nat.sub_le`. The all-low condition is transported by the same pointwise equality.
3. `width_fits_fixed_spacing` isolates the scalar inequality: w≤28+t 和 t≤17 imply w<46. The proof's arithmetic has no closed iterated history.
4. `pumping_seed_residues` isolates the unchanged residue argument: the accepted seed residues 和 private factor residue yield pumpingSeed B≡0 mod11 和 ≡7 mod9.
5. `window_from_abstract_history` assembles the fourteen fields with abstract B/n/m/F/D/W/Q. It contains no concrete seed, initial column definition, iterPairs, packet factor or pumping definition. It retains the incoming seven-clock list, width at7, all eleven prefix values, upper cut6, future nine-clock list, seven head pairs, width at16, terminal all-low row 和 first palindrome at17.
6. `family_seed_window` instantiates these helpers with the accepted seed 和 unchanged pumping definitions. Its canonical/history evidence comes from the accepted APIs 和 unchanged copy lemmas. Its body contains no omega, simp or choice construction.

The existing nine other private declarations, including the five fixed copy lifts 和 final variable separation, are byte-identical. Source-level theorem decomposition is the proposed depth repair. This checkpoint makes no measured claim that kernel depth, time or memory improved.

## Preserved mathematics 和 relevance

For each B, the exact theorem still asserts one numeric orbit whose seventeen-step history has width B+2898+W t, starts at width B+2926, has residues 0 modulo11 和 7 modulo9, realizes the same seven incoming 和 nine future steps, 和 first reaches a palindrome at17. The canonical functions, scalar orbit identities, columns, reflected cuts 和 palindrome assertions all concern that same orbit.

This finite-horizon family is relevant to the limitations of local predecessor/future exclusions. It supplies no original196 occurrence. The separate exact-numeral image obstruction, other digit splits, 和 the oldest folded-prefix obstruction remain distinct statements with their own verification status.

## Verification 和 recovery

The paired candidate is 4de6c89fa4d430bde6b928f5674e8028eb4710b5; complete readbacks match the source 和 audit pins. AUTHOR_CHECKS.json records 47 executed author source checks, including exact forward/inverse reconstruction of two source regions, unchanged public type/audit/options/imports/definitions 和 all prior private code outside the modulo proof. The executed verifier is saved as verify_source_delta.js. These are structural checks, not Lean kernel verification or independent review.

The full source 和 full imported audit are in sources/. SOURCE_DELTA.json contains the actual before/after text, including the entire replacement proof region. API_BINDINGS.json preserves exact dependency signatures 和 immutable source pins. CHECKPOINT.json records the accepted-copy reuse boundary 和 outstanding independent source review, strict changed-family compilation, same-object replay 和 full audit. All native work remains root-owned; the accepted copy must be restored from its original object.

## Independent Core compatibility correction

R134's active source review identified that Lean 4.19 `rw` attempts reducible reflexivity after its rewrites. After the induction hypothesis, the remaining modulo goal is closed arithmetic, so the following explicit `rfl` could see no goals. The current pair uses `rewrite [Nat.pow_succ, Nat.mul_mod, ih]` followed by the same `rfl`. This is a static compatibility correction, not a measured native failure. Exactly that five-byte token extension distinguishes current pair 4de6c89fa4d430bde6b928f5674e8028eb4710b5 from bcae93d434509484a84aa0436c3ffd211d89adf1. All other source bytes 和 the full audit are identical; REVIEW_CORRECTION.json preserves the complete reversible substitution 和 reviewer-provided Core file bindings. The original bcae/bbf checkpoints remain immutable historical records.
