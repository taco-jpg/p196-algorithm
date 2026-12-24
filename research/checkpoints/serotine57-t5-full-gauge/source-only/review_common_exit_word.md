# CommonExitWord static mathematical/API review

Reviewed source: `gauge/CommonExitWord.lean.txt`, SHA256 `75d896e792603d0b803ee1ba04dc5795c4d8f1bfa81b98bad1f96f905741ea0f`.

**Static review PASS: no remaining concrete statement, mathematical, or inspected API blocker found.** This source has no native acceptance from this review.

## Exact digit reconstruction

The fixed-padding injectivity argument retains both boundedness 和 equal list length. Appending the same leading one makes both lists canonical, while equal lengths preserve equality of their appended values. The accepted `Agent120.Neutral.digits_val` theorem recovers equality of the full appended lists. Reversal exposes equal leading ones; `List.cons.inj` cancels them, 和 a second reversal recovers the original padded words. This remains valid when the original words have leading zeroes.

The explicit word is least-significant-digit first:

```lean
[8, 7] ++ List.replicate (k-4) 9 ++ [1, 1]
```

Its value follows from the accepted `X07FiveReturn.value_nines`. For `n=k-4`, the value is `78 + 100*(10^n-1) + 11*10^(n+2) = 12*10^(n+2)-22`. The proof consumes the existing additive nines identity, preserving the bounds of natural-number subtraction. Equal length 和 equal value therefore determine the entire actual bounded word, without a separate numeric-prefix assumption.

The boundary `k=4` is included: the middle block is empty 和 the word is `[8,7,1,1]`, with value `1178`. Reversal places `[1,1]` first, giving signed prefix `[7,6]` at every permitted width.

## Full-family exclusion

`common_exit_no_full_five_source` extracts the original complete `FamilySource` witness. Its own width bound supplies `k>=5` whenever membership is assumed. The accepted realization-length theorem identifies that witness's exact length. Its quotient equation is therefore `10^k - val A = 88*10^(k-2)+22` at the same exponent.

The accepted complementary-value identity bounds the subtraction. Combined with `10^k = 100*10^(k-2)`, it yields the exact complement value required by the reconstruction theorem. The actual signed prefix `[7,6]` contradicts the full T5 pattern's first two entries `[1,5]`.

The wrapper uses `k=h+1` with `h>=3`, including the width-four boundary. It establishes only the same numeric-source exclusion; it supplies no assertion about preceding scalar dynamics or ordinary-orbit timing.

## API 和 proof-script checks

The inspected accepted signatures of `Canonical`, `digits_val`, `val_append`, `value_nines`, `comp_value`, 和 `realization_length` match their uses. The `hpower` rewrite is the ordinary power-addition identity followed by numeral reduction 和 commutativity.

Two redundant-tactic risks identified in historical source `de198a97` were repaired by the owner: `rw [List.getLast?_append] <;> rfl`, 和 the finite-prefix reverse simplification followed by `<;> rfl`. Each tolerates the preceding tactic already closing the goal. Exact comparison confirms these are the only source changes 和 all four public theorem statements/proof bodies remain byte-identical.

The only direct import is accepted `P196.X07FiveReturnFullGauge.Main`. No `LiteralPrefix`, `PaperX07NextExit`, new trajectory proof, or additional unverified dependency is introduced. The four public statements concern exact digit reconstruction or the same numeric source exclusion; they do not claim all-family closure, actual 196 reachability, or P196 resolution.

Remaining validation is the actual compiler, official replay, 和 endpoint audit for these exact bytes. This review launched none of those processes 和 changed no source or publication reference.
