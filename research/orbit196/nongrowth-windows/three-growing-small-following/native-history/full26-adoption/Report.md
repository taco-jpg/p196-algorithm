# Full26 DATA reuse recommendation

## Recommendation

Recommend Root adoption of one exact conditional endpoint:

`P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following`.

Selected source `473db49da1ad5141fe19de491722a8e9ba62d7ea`, unchanged full26 audit `eae7201cd7ddd54f5493890387b9ec1b7471dda1`, genuine actual result `c141c1e83a4fbdf84ec0ad1770b24c3d025fded9`, independent packet `c2a7a76dd9a84b19d1d495d7d5cc4107a191be7e`, 和 publication receipt `628f406b43b77acb299f212a304049d239d3d9f9` remain literal.

This recipient packet reuses the existing 160-check / 28-group independent acceptance. Root's supplied ledger snapshot is 328; this lane makes zero ledger mutations. Final Root adoption 和 final count remain NULL.

## Exact mathematical scope

The 26 arguments consist of four coefficient words, width/index, three admissibility hypotheses, two index bounds, three growth equations at the row boundaries, three complete nextColumns maps, three previous-column values, three entering low-carry values, 和 the three current/following-column facts.

The SAME rows are `f → a → e → d`, with source widths `L`, `L+1`, `L+2`. The explicit previous-column values are `(0,0,8)`, the entering low carries at `i` are zero, `f i=9`, `d i=9`, 和 `d (i+1)≤1`. The interface adds no `Admissible d` premise.

| `f(i+1)` | `a(i)` | `e(i)` | `a(i+1)` | `e(i+1)` | `d(i+1)` | reflected `f(i)` | reflected `a(i)` | reflected `a(i+1)` |
|---:|---:|---:|---:|---:|---|---:|---:|---:|
| 0 | 9 | 10 | 9 | 9 | `backCarry e (L+2) (i+1)` | 0 | 1 | 1 |
| 1 | 9 | 10 | 10 | 0 | 1 | 0 | 1 | 1 |
| 9 | 10 | 1 | 9 | 0 | 1 | 1 | 1 | 0 |

The zero arm preserves the reflected-carry equality. Replacing it with a fixed `d(i+1)=0` would strengthen the accepted theorem.

This supplies a conditional adjacent-column restriction when a caller establishes every full26 premise. The source's high17 F11 motivation remains a caller obligation. Actual196 occurrence, originalPal membership, a universal predecessor selector, 和 global branch closure are outside the statement.

### Complete literal statement

```lean
theorem three_growing_nine_small_following
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1) :
    (f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9) ∧
    (f (i+1)=0 →
      a i=9 ∧ e i=10 ∧ a (i+1)=9 ∧ e (i+1)=9 ∧
      d (i+1)=backCarry e (L+2) (i+1) ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=1 →
      a i=9 ∧ e i=10 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=9 →
      a i=10 ∧ e i=1 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=1 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=0)
```

The complete selected Lean source 和 imported audit are preserved separately. The audit applies every argument in the original order:

```lean
exact P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
```

## Existing native acceptance

| Existing call | Status | Active seconds | Cleanup seconds |
|---|---|---:|---:|
| Source compile | PASS, exit 0 | 5.947649949999686 | 0.0004578769985528197 |
| Official default same-object replay | PASS, exit 0 | 2.6953942379986984 | 0.0004215540011500707 |
| Full26 imported audit | PASS, exit 0 | 0.3728589700003795 | 0.00039108800046960823 |

Current changed-proof scope: **9.015903157998764 active seconds**, **0.0012705190001724986 cleanup seconds**. Compile 和 audit observe exactly `propext`, `Classical.choice`, `Quot.sound`. Empty replay stdout is preserved as replay evidence; it is not treated as an axiom query.

Accepted module object: `31cf72f797af8ca0de987deb75ff5f23760da48a`, 2,069,648 bytes, SHA256 `2e808dc9ea64b0249a22dbe476a6b02c8a76825a2c2fc2fcaead0d4902a4a72a`. Its identity is unchanged through the genuine replay 和 imported audit.

The recorded Foundation source/object/ilean identities are `8a865176625283648a8a20dd2411ed77670eb0a2`, `63f80c5d3211e3835241337b7622593246519fb3`, 和 `2b9c09be7e4e93f2ec15efe01ef1b66dab81e8b4`. The exact recorded compiler/checker/library descriptors remain in the complete plan. This packet introduces no new runtime-equivalence claim.

## Failure charges remain separate

Original source `feaef353b09b07877711520d4b27d54a990f86fe` has a complete failed result `d33f42f2a2a49781e59f8bbaabf4606955af9090`: one compile, exit −9, `MODULE_ACTIVE_LIMIT`, **179.83499757299978 active seconds**, **0.016326891998687643 cleanup seconds**. Original CPU lexeme: `179.23182899999998`. Empty captured logs do not identify the stalled declaration; it remains `UNKNOWN`.

Activation `ac859594f1c4849dd0798a443640b609fb4ee19b` expressly preserves that debit 和 authorizes the separate changed-proof scope: 180 active / 5 cleanup seconds, with a 30-second replay ceiling. Zero prior cost in the selected scope does not erase the failed scope or reset the original177 group.

## Preserved source evidence

The original three private helpers (`back_bit`, `growing_balance`, `column_constraints`), six growth-equation facts, nine column facts, public header, imports/options, 和 full audit remain supported by literal source 和 existing review `6af70ccddd3f80910e483ccfffa7c2c99a30610a`. That source review is preserved without replay. The selected source's `SOURCE_ONLY_UNCOMPILED` comment is historical author text; the later actual result records acceptance of those exact bytes.

## Recipient custody 和 limits

The complete peer packet contains 51 exact members: 46 original-text occurrences represented by 36 unique original bodies, custody manifests, independent review material, 和 four lossless encoded own products. This recipient authenticated every member's UTF8 bytes/Git/SHA record against the peer packet 和 publication receipt, plus canonical base64/compressed identities for the four encoded products. Gzip inflation 和 raw product revalidation were not performed; existing independent binary custody remains the acceptance authority.

The upstream ZIP descriptor is preserved as reported provenance. This lane did not acquire or validate that local ZIP. No omitted originals were reconstructed. Every original member is addressable in the publication map; the complete upstream packet is preserved as a single original body.

Current operations: one DATA byte-custody construction; zero mathematical reproofs, Lean/native calls, actual-reader calls, historical source/peer gate replays, provider-original/archive requests, ref mutations, or ledger mutations. Related native-controller/DATA authorship is disclosed; this packet does not replace the upstream independent verdict.

Publication directory: `research/checkpoints/serotine90-zero-gap-predecessor/adopted-full26-three-growing-nine/`.
