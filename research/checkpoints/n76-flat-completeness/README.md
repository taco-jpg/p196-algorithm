# Original decimal seams and the addressed integer model

This is an isolated Lean 4.19.0 checkpoint outside the active build. The reverse implication was missing from the accepted [FlatValuation record](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199284).

## Arbitrary width

In `N76LiteralBridge.FlatComplete`, `original_integer_rows_iff` proves `First228 Q ↔ IntegerRows228 Q` for the same three laps, including 227→0. The new implication uses `accept_realized`, with both carry lists given explicitly by the actual trace of the word and its reverse. It also retains both gates, affine padding and the whole output equation. The converse is the accepted `integer_rows228_original`. The empty seam requires no exception.

## Width 64 and uniqueness

The checked equivalence `flat_iff_original` relates `First228 Q ∧ Width64 Q` to existence of a total natural valuation satisfying the original `FlatRows` and decoding to Q at every modulo-228 row. Here `Width64` quantifies exactly the 228 physical words. The explicit `encode Q` uses q addresses 0–14591, low addresses 14592–29411, and reversed high addresses 29412–44231. `read_low` and `read_high` identify the full 65-entry traces in normalization order. `aligned_flat` checks all output columns using the accepted equal-length result, so a shortened zip cannot suffice.

`root_determines_all` proves something stronger than uniqueness for a given Q. Two FlatRows valuations agreeing on qCells at row 0 agree on every cell with index below 44232. The original deterministic successor fixes the rest of the words and the digit bounds fix carries in opposite directions. `encoded_unique` gives the concrete representative. No claim of uniqueness beyond the addressed block is made. The optional attempt to import the wider CountFlux chain for a root-only width hypothesis timed out on CarryCountCuts at 220 seconds, without any Lean diagnostic. The current proofs need only the explicit width predicate, so no such provider was used.

## Reproduction

Use Lean 4.19.0 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. The 78 source hashes in `evidence/providers.json` match the two-part [accepted manifest](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199865) (SHA256 087b3a11e0f254d3ebf512191b39817cde390b26bd0913c5bc2e40cc86de46e3), at [c3443630](https://github.com/taco-jpg/p196-algorithm/commit/c34436304d7a1da2db78d7c9bfd31ba70d5b3d4d), including CroppedStep, IntegerRows, FrozenVector and FlatValuation. Seventy prior object and source pairs were hash checked and used read-only. The five missing import objects and the three affected by an older WidthFourFrames proof were compiled from the exact pinned source, with no replay of accepted providers. Full import logs and the unsupported initial memory option are in `evidence/imports.json`. No original query or artifact intake was repeated.

Set `LIB` to the absolute import root holding the matching objects and `LEAN_PATH=$LIB`. Run these commands from the checkpoint directory for each new module, in order. The audit source checks the full imported signatures as well as the allowed endpoint axioms.

```sh
export LEAN_PATH="$LIB"
mkdir -p "$LIB/P196/N76LiteralBridge"
for name in TraceRealization AddressedRealization PackedPhysical RootDetermination; do
  (cd src && lean -j1 -o "$LIB/P196/N76LiteralBridge/$name.olean" "P196/N76LiteralBridge/$name.lean") &&
  (cd src && lean4checker "P196.N76LiteralBridge.$name") &&
  (cd audit && lean -j1 "$name.lean") || exit 1
done
```

The logs record the Lean and checker output. A silent checker exited 0. Compiler, checker and imported audit were run once on the successful source and same object. Diagnostic attempts are retained outside the active sources. The local checks are distinct from any repository-wide gate or independent acceptance.

## Scope

Original decimal 196 remains undecided. No candidate, physical entry from 196, unrestricted exclusion, or operational semantics of Python, SciPy, NumPy or a solver follows.
