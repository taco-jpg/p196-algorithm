> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/n76-flat-completeness/README.md).

# Original decimal seams and the addressed integer model

This is an isolated Lean 4.19.0 checkpoint outside the active build. The reverse implication was missing from the accepted [FlatValuation record](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199284).

## Arbitrary width

In `N76LiteralBridge.FlatComplete`, `original_integer_rows_iff` proves `First228 Q ↔ IntegerRows228 Q` for the same three laps, including 227→0. The new implication uses `accept_realized`, with both carry lists given explicitly by the actual trace of the word and its reverse. It also retains both gates, affine padding and the whole output equation. The converse is the accepted `integer_rows228_original`. The empty seam requires no exception.

## Width 64 and uniqueness

The checked equivalence `flat_iff_original` relates `First228 Q ∧ Width64 Q` to existence of a total natural valuation satisfying the original `FlatRows` and decoding to Q at every modulo-228 row. Here `Width64` quantifies exactly the 228 physical words. The explicit `encode Q` uses q addresses 0–14591, low addresses 14592–29411, and reversed high addresses 29412–44231. `read_low` and `read_high` identify the full 65-entry traces in normalization order. `aligned_flat` checks all output columns using the accepted equal-length result, so a shortened zip cannot suffice.

`root_determines_all` proves something stronger than uniqueness for a given Q. Two FlatRows valuations agreeing on qCells at row 0 agree on every cell with index below 44232. The original deterministic successor fixes the rest of the words and the digit bounds fix carries in opposite directions. `encoded_unique` gives the concrete representative. No claim of uniqueness beyond the addressed block is made. The optional attempt to import the wider CountFlux chain for a root-only width hypothesis timed out on CarryCountCuts at 220 seconds, without any Lean diagnostic. The current proofs need only the explicit width predicate, so no such provider was used.

## Seven paired rows and one directional trace

For two original First228 streams at offsets congruent modulo 76, start at any odd source row. Seven complete low/high carry pairs agreeing between them force equal lengths and coordinate differences divisible by 16 on the next row (`seven_modulus`). If the streams differ, some coefficient at that row differs by exactly 16 and its two outgoing carries both disagree, in the same direction (`seven_or_opposite`, `opposite_breaks_both`). This uses the actual coefficient bound 18. Thus either one of the two full traces on the eighth row, together with the seven pairs, determines the entire periodic seam (`fifteen_traces`). The comparison is valid across 227→0. The theorem `arbitrary_start` ignores any initial even row.

The width-64 corollary `key_determines_all` compares FlatRows assignments on the 15 corresponding addressed carry blocks alone. Equality there suffices for equality at all 44,232 addresses.

## Necessary disagreement count

At every width, if `First228 Q` and `Q 0 ≠ Q 76`, compare the four full traces at source rows 2i+1 and 2i+2 with the corresponding traces one lap later. At least one such packet differs in any four consecutive positions, including wrap. At a common residue modulo 38 the three cyclic comparisons have weight 0, 2 or 3. The proof of `circular_thirty` uses the extra weight in the four windows containing any 2, or divisibility by 3 if no 2 occurs. The result `thirty_lap_disagreements` gives at least 30 unequal packet comparisons out of 114. This is a lower bound on packets, with no assertion of attainability or exclusion.

## Excluding long and frequently recurring E8 interiors

This addresses [the same-Q question](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173770071). In `N76LiteralBridge.FlatComplete` the pattern `cell8 t x` is entry x modulo 8 in [0,16,5,8,3,11,14,9] at even times and [10,7,12,13,11,5,7,4] at odd times. These are exactly the two lists in [FrontierZeroCycle](https://github.com/taco-jpg/p196-algorithm/blob/21b0a49914020c33ad48952b4e40bec32a4de0bb/lean/P196/NeutralNineCap/FrontierZeroCycle.lean) (blob 0f285f8108cc0a45bdd678044e4465006744386f). The [E8 schedule](https://github.com/taco-jpg/p196-algorithm/blob/21b0a49914020c33ad48952b4e40bec32a4de0bb/lean/P196/NeutralNineCap/EightBulkRotation.lean) has blob 0a3382c02ccafa8d5950f59f9f9c2bfdf196f0ec. These are specification references. The proof imports only the literal seam closure through SevenModulus and works directly with the raw values.

* `EightBand (row Q s) s B W r` says that columns B through B+W−1 exist and equal `cell8 s (i+r)` at each physical index i. No conditions on the remaining coefficients are added to First228. The starting time, offset B and rotation r are arbitrary.
* `literal_motion` checks the 76 actual frames against the cumulative crop C(t)=⌊10t/76⌋. `scan_low`, `scan_high` and `literal_interior` derive both bits from the very same physical row. The exceptional even-phase 9 can pass through a carry. `eight_step` treats its two neighboring cases using the actual upstream 14 or 0. No cap ports or boundary bits are prescribed.
* `band_propagates` gives sufficient margins for any number n of physical edges, in coordinates x=i+C(s+n). The left test is B+C(s)+n+marginL ≤ x and the right test is 7x+4n+marginR < 7(B+C(s)+W). The residue-specific margins are at most 1 and 9. With n=228 and W≥361, both tests hold at i=B+199. The cumulative crop advances by 30, shifting the tile by six. Every residue differs there. `band_conflicting_cell` exposes this precise conflict and `no_long_eight_band` closes it with the actual 227→0 edge. No minimal-length assertion is made.
* `visible_link` uses two protected coefficients to determine an independently observed rotation. `moving_cut_gap` proves that for a 228-periodic cut, with the two-column inequalities of `Overlap cut W D` and 11D+23 < 7W, some D consecutive rows have no such W-cell observation at those cuts, at any rotation. The cut is allowed to move. For fixed B, `fixed_cut_gap` needs only the width inequality. In particular `two_tile_gap` gives eight consecutive misses at width 16 and `eight_tile_gap` gives 38 consecutive misses at width 64. Each is a per-cut statement. There is no assertion that one particular time interval works at every cut.

The eight E8 modules have 21 checked public endpoints, with run logs in `evidence/E8-runs.json` and `evidence/E8-gap-runs.json` plus individual source, object and diagnostic records. They do not construct a ReturningRightCaps witness or exclude all shorter, sparser appearances.

## Reproduction

Use Lean 4.19.0 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. The 78 source hashes in `evidence/providers.json` match the two-part [accepted manifest](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8066199865) (SHA256 087b3a11e0f254d3ebf512191b39817cde390b26bd0913c5bc2e40cc86de46e3), at [c3443630](https://github.com/taco-jpg/p196-algorithm/commit/c34436304d7a1da2db78d7c9bfd31ba70d5b3d4d), including CroppedStep, IntegerRows, FrozenVector and FlatValuation. Seventy prior object and source pairs were hash checked and used read-only. The five missing import objects and the three affected by an older WidthFourFrames proof were compiled from the exact pinned source, with no replay of accepted providers. Full import logs and the unsupported initial memory option are in `evidence/imports.json`. No original query or artifact intake was repeated.

Set `LIB` to the absolute import root holding the matching objects and `LEAN_PATH=$LIB`. Run these commands from the checkpoint directory for each new module, in order. The audit source checks the full imported signatures as well as the allowed endpoint axioms.

```sh
export LEAN_PATH="$LIB"
mkdir -p "$LIB/P196/N76LiteralBridge"
for name in TraceRealization AddressedRealization PackedPhysical RootDetermination SevenModulus OppositeOutlets ShortHistory AddressKey CircularThirty ThirtyPackets ScanReset InteriorMotion EightCells BandMargin EightStep BandObstruction BandLink BandGaps; do
  (cd src && lean -j1 -o "$LIB/P196/N76LiteralBridge/$name.olean" "P196/N76LiteralBridge/$name.lean") &&
  (cd src && lean4checker "P196.N76LiteralBridge.$name") &&
  (cd audit && lean -j1 "$name.lean") || exit 1
done
```

The logs record the Lean and checker output. The six shorter-history and packet modules have timings in `evidence/short-runs.json` and source and object hashes in their individual receipts. The initial OppositeOutlets run reached the 300-second limit. The repaired sources passed under the shared single-job lock. A silent checker exited 0. Compiler, checker and imported audit were run once on the successful source and same object. Diagnostic attempts are retained outside the active sources. The local checks are distinct from any repository-wide gate or independent acceptance.

## Scope

Original decimal 196 remains undecided. No candidate, physical entry from 196, unrestricted exclusion, or operational semantics of Python, SciPy, NumPy or a solver follows.
