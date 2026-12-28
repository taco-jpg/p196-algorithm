# Measured oldest-forward fourth-column carry split

## Exact change

The original native119 diagnostic saved by Root identifies the single `omega` invocation at source line 94:50, proving

`T = 9 ∨ (14 ≤ T ∧ T ≤ 17)`.

The repair changes only that invocation, within `oldest_fourth_scalar`, to an explicit split of the already bounded low carry `tl`. Source core b2351eff5d9f34f52d2cd261fcf4066a6b90ee9f is a source-only child of the retired inactive commit d61004de00c358f2784a651ebb09210908436537. It does not mutate a ref or workflow.

The one exact frame in REPAIR.json transforms all 15,787 original source bytes to 16,065 repaired bytes, a 278-byte increase. Its inverse recovers the original source exactly. Six other private declarations, the complete public proof and the complete 5041-byte raw public type remain literal. The original 5628-byte audit at ad5db125199cc76cdb6b39a98677882a50ea2f46 remains the authority; the current copy is documentary.

## Why the two branches suffice

The retained cell is `NgCell T 0 1 S tl th`. Its existing hypotheses include

- `tl ≤ 1` and `th ≤ 1`;
- `tl = (T+0)/10`;
- `1 = (T+th)/10`;
- `S+10*(tl+1) = 2*T+0+th`.

The preceding unchanged line has already proved `9 ≤ S ∧ S ≤ 14`.

For `tl=0`, the low quotient gives `T≤9`. The high quotient and `th≤1` give `T≥9`. Hence `T=9`. This preserves the valid wrap row; it is not discarded by a blanket assumption that the low carry is one.

For `tl=1`, the existing emission simplifies exactly to `S+20=2*T+th`. The same bounds give `28≤2*T≤34`, so `14≤T≤17`. The new local equality is obtained from the original emission using only the case equality and numeral/add-zero simplifications. No new mathematical premise is introduced.

The scalar statement and every later derivation remain unchanged. A peer, v1_minimal_review, independently checked these two local algebraic branches and the carry ports. That limited consultation is attributed in REPAIR.json; it is not a genuine review of the repaired complete source. Root owns that review and any future native execution.

## API and validation

The only public endpoint remains

`P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestForwardFourthProfile.actual196_sixteen_nine_small_oldest_forward_fourths`.

The raw source and imported-audit types are 5041 bytes each; their outer-whitespace-trimmed versions are 5035 bytes. All ten explicit arguments remain `k W u d hcanon hW hu h0 h1 h2`. API_BINDINGS.json contains all four complete source/audit maps, and CURRENT_BINDING.json supplies the actual repaired source commit and unchanged original audit authority.

The author gate returns 67 checks and zero failures. It authenticates ten complete ordinary references totaling 192,086 bytes, the exact inverse, all literal declarations, public type/proof preservation, the saved diagnostic identity and the two branch bounds. It does not run a new scalar census, formal intake/parser, Lean, native replay or accepted proof.

The diagnostic is read only from Root's already saved immutable ordinary Git file. No original endpoint, archive or opaque object is acquired. Other modules are not reclassified by the author checker. Compilation of this repair and genuine source review remain pending; original196 remains undecided.

## Reproduction

With all referenced immutable objects already available in an ordinary repository checkout:

```sh
node reproduce.mjs /absolute/path/to/p196-algorithm
```

This uses read-only `git show` on the exact reference list and performs no fetch. Alternatively, provide a JSON object mapping each AUTHOR_INPUTS.json role to its complete UTF-8 text:

```sh
node reproduce.mjs --texts-json /absolute/path/to/complete-texts.json
```

The reviewer/author returned-runner path evaluates the saved adapter, checker and hash utility directly in memory over that complete map, without a local executor.
