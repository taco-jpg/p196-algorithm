# Original decimal seams and the addressed integer model

This is an isolated Lean 4.19.0 checkpoint outside the active build. The reverse implication was missing from the accepted [FlatValuation record](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199284).

## Arbitrary width

In `N76LiteralBridge.FlatComplete`, `original_integer_rows_iff` proves `First228 Q ↔ IntegerRows228 Q` for the same three laps, including 227→0. The new implication uses `accept_realized`, with both carry lists given explicitly by the actual trace of the word and its reverse. It also retains both gates, affine padding and the whole output equation. The converse is the accepted `integer_rows228_original`. The empty seam requires no exception.

## Reproduction

Use Lean 4.19.0 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. The 78 source hashes in `evidence/providers.json` match the two-part [accepted manifest](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199865) (SHA256 087b3a11e0f254d3ebf512191b39817cde390b26bd0913c5bc2e40cc86de46e3), at [c3443630](https://github.com/taco-jpg/p196-algorithm/commit/c34436304d7a1da2db78d7c9bfd31ba70d5b3d4d), including CroppedStep, IntegerRows, FrozenVector and FlatValuation. Seventy prior object and source pairs were hash checked and used read-only. The five missing import objects and the three affected by an older WidthFourFrames proof were compiled from the exact pinned source, with no replay of accepted providers. Full import logs and the unsupported initial memory option are in `evidence/imports.json`. No original query or artifact intake was repeated.

Set `LIB` to the absolute import root holding the matching objects and `LEAN_PATH=$LIB`. Run these commands from the checkpoint directory for each new module, in order. The audit source checks the full imported signatures as well as the allowed endpoint axioms.

```sh
export LEAN_PATH="$LIB"
mkdir -p "$LIB/P196/N76LiteralBridge"
for name in TraceRealization; do
  (cd src && lean -j1 -o "$LIB/P196/N76LiteralBridge/$name.olean" "P196/N76LiteralBridge/$name.lean") &&
  (cd src && lean4checker "P196.N76LiteralBridge.$name") &&
  (cd audit && lean -j1 "$name.lean") || exit 1
done
```

The logs record the Lean and checker output. A silent checker exited 0. Compiler, checker and imported audit were run once on the successful source and same object. Diagnostic attempts are retained outside the active sources. The local checks are distinct from any repository-wide gate or independent acceptance.

## Scope

Original decimal 196 remains undecided. No candidate, physical entry from 196, unrestricted exclusion, or operational semantics of Python, SciPy, NumPy or a solver follows. The width-64 packing and uniqueness steps are in progress.
