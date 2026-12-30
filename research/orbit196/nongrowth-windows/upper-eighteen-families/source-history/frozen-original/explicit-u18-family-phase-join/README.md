# Explicit U18 seed family with complete modulo-99 phase alignment

Status: all five public join endpoints passed strict Lean 4.19.0 compilation, the original official unchanged-object kernel replay, and a separately imported full type/proof/axiom audit. Decimal P196 remains unresolved.

## Exact mathematical result

Let `seed n` be the positive decimal integer written

`1499 ++ 8^(n+7) ++ 7^(n+7) ++ 5300`,

where an exponent denotes repetition of that digit, not exponentiation of an integer. Its canonical width is `22+2*n`.

The new module `U18ExplicitSeed`, namespace `P196.Direct196Nongrowth.U18Explicit599`, proves:

- `represents_family`: this exact numeric seed represents the already accepted folded word `([1,4,12,14] ++ replicate (n+7) 15, none)`.
- `explicit_first_palindrome`: its original numeric reverse-and-add orbit has no palindrome at any time below 15 and has a palindrome at time 15.
- `explicit_eight_ancestor_row`: at time 8 the SAME numeric orbit represents `([11,7,18,12,4] ++ replicate (n+7) 6, none)`, whose width is `24+2*n`.
- `explicit_all_rows`: every time through 14 represents the corresponding accepted stage in the same actual numeric orbit.
- `explicit_family_and_phase`: for every natural r, the seed with n=2*r has the above folded realization and first palindrome at 15, while for EVERY natural t,
  `orbit (seed (2*r)) t % 99 = orbit 196 (38+8*r+t) % 99`.

The complete phase equality for all t is imported from the independently accepted `U18SeedDigits.all_orbit_phases_match196`, published at 8dd94f635640d36e33d9aadf5a7563a5a649de8f. The whole folded family and all fifteen physical rows are imported from the accepted U18WidthData/U18WidthProof packet at 83253aed8121428330e64f6994061059e5a0f2fe.

This closes the explicit numeric-to-folded identification that those two packets did not separately supply. It shows that unbounded width, eight actual incoming ancestors into this U18 family, its subsequent fifteen-step history, and complete modulo-99 phase agreement with suitable 196 ages coexist with eventual palindromes. No member is asserted to lie on the 196 orbit. The theorem does not establish arbitrary incoming depth, all desired actual-age width bounds, impossibility of all finite automata, or a proof/disproof of P196.

## Native verification and exact scope

Only the NEW join module was compiled/replayed/audited. All 40 accepted imported object identities were reused. The original 37-object closure was found byte-for-byte in the current668 cache, with exact source siblings, by607's read-only intersection at 4789a79820f276fb070458f719352aa8654484b6. Two accepted family objects were restored from existing Git carriers; the accepted phase object was retained unchanged.

The first join compile failed with exactly two local errors: an insufficient list-index simplification and a missing namespace opening for `width`. Its original source and actual started/terminal/log bodies are retained. The repaired source changes only those proof/import-scope details. It passed compilation in 3.106588881s, unchanged-object replay in 1.897887689s, and imported audit in 1.539565713s. Actual argv, source/object hashes and resource measurements are in the original stage receipts.

Every public endpoint depends only on `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs, custom axioms, or native-decide dependencies. The full audit output is retained, including multiline type and axiom output.

Earlier monolithic explicit-seed timeout and all five phase-module failures remain in their separately published historical packets. This successful join does not rewrite their outcomes. The older missing-provider lookup remains historically accurate; the newer positive cache intersection supersedes the missing-byte condition.

## Recovery and reuse

`RESULT.json` binds exact source/audit/object/transport identities and all three successful stage receipts. `JOIN_PROVIDER_RECOVERY.json` records the complete already accepted provider bindings. The original binary object is transported losslessly as `objects/U18ExplicitSeed.olean.gz`; its decoded hash is recorded separately.

Do not recompile accepted providers to reproduce custody. Restore their exact bodies from the original family/phase/custody packets, and use this source only for a deliberate new verification or further mathematical development. Incomplete historical source revisions stay outside the verified main source tree. No repository-wide acceptance is inferred from this checkpoint.
