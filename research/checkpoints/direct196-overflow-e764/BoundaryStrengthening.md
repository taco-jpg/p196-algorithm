# Direct 196 overflow boundary: source handoff

## Verification status

The two source changes below are complete Lean drafts for the parent's hosted Gate4. No local Lean build, dependency reconstruction, separate workflow, or new census was run by this author. Compilation and official kernel replay are pending. The previous `remaining_four_prefixes` theorem is preserved.

## Exact source objects

- `lean/P196/Direct196Overflow/Boundary.lean`: `adb61fec6fec5a9fcfb94dd483ba9e0bd8b100b5`.
- `lean/P196/Direct196Overflow/DigitBoundary.lean`: `17ad769640968ab4a2322967614c699846e48010`.
- New imported certificate `Prefix1011Fifth.lean`: `fe56b9aae5973708ab4af09008ea250e7e4fca87` (author cap_return; its finite checks share the same pending hosted gate).

Additional unchanged source APIs were read at exact commit `48aaf16d3595e5cc262c6d53e906f4fd78814932` and matched the donor bytes:

- `Agent117P2641/Agent124PrefixL.lean`: `17fc2a9f8d1c60db1e86e4edeca3e4ef02470b50`, defining `StartsL` and `PalStartsL`.
- `Agent104P620Witness/ActualPrefix.lean`: `bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647`, supplying `lowDigits_segment`.
- The donor `Agent104P620Witness/Agent124PrefixK.lean` supplies the existing `getD_range_map` interface and has blob `9d68408664dbc5d4f2ef39015b5cb0cbb7a37397`.
- Foundation source remains `8a865176625283648a8a20dd2411ed77670eb0a2`.

## New mathematical statements

For arbitrary time `t`, canonical digits `d` of `orbit 196 t` of width `L`, actual final carry `carry (columnSum d L) L = 1`, and actual palindromic successor `Palindrome (orbit 196 (t+1))`:

1. `Direct196Overflow.Boundary.remaining_two_four_prefixes` concludes
   `wordPrefix (columnSum d L) 4 = [11,0,11,0]` or `[11,11,0,0]`.
2. `Direct196Overflow.DigitBoundary.remaining_two_digit_prefixes` concludes
   `PalStartsL [1,1,1,1] (orbit 196 (t+1))` or
   `PalStartsL [1,2,1,0] (orbit 196 (t+1))`.

Both are necessary conditions. Neither theorem asserts that either alternative occurs. Neither excludes ordinary non-overflow palindrome steps or resolves the 196 conjecture. The first source alternative `[11,0,11,11]` is eliminated only under the retained actual palindromic-overflow premises; it is not claimed absent from the ordinary orbit without those premises.

## Source-column proof

The accepted finite-100 exclusion forces `t+1>100`. The existing `numeric196_width_bounds t` supplies canonical width `W` with `t+11 <= 4*W`; `canonical_unique` identifies `W=L`, giving `5<=L`. Thus the fifth source column is present.

The old three-way four-column theorem reduces the task to `[11,0,11,11]`. The existing exact overflow-palindrome characterization gives `q 4=0` or `q 4=11`, where `q=columnSum d L`. These two five-column words are exactly `Prefix1011Fifth.target 0` and `target 1`. `projectK_long` is applied only after the actual width bound. The new certificate's ordinary-source exclusion eliminates both alternatives without any additional port, realization, or time-alignment premise.

Cap_return independently reviewed Boundary blob `adb61fec` and reported semantic/API PASS: source and successor times, width transfer, both Fin2 targets, and final-carry scope are consistent. This is not a compilation claim.

## Decimal-digit consumer

A private adapter uses `canonical_next_overflow` to obtain the actual successor's canonical digits `extended q L` of exact width `L+1`. `palindrome_value_iff` supplies full reflection of that entire numeral. Since the four low positions are strictly below `L`, they are the actual `output q` digits, not appended-carry positions.

The existing `lowDigits_segment` is instantiated with start0 and length4, so its incoming carry is the actual carry0=0. Kernel-definitional four-column reductions are:

- `lowDigits [11,0,11,0] 0 = [1,1,1,1]`;
- `lowDigits [11,11,0,0] 0 = [1,2,1,0]`.

The existing range-map indexing lemma converts the low-output list equality to individual digit equalities. Full canonical palindrome reflection then gives the same four digits from the most significant end, exactly as required by `PalStartsL`. The numeric target remains `orbit 196 (t+1)` throughout; no raw pairword is mistaken for its represented integer or shifted by another step.

## Endpoint intake

Preserve the old registered endpoint:

- `Direct196Overflow.Boundary.remaining_four_prefixes`

Add:

- `Direct196Overflow.Boundary.remaining_two_four_prefixes`
- `Direct196Overflow.DigitBoundary.remaining_two_digit_prefixes`

The private adapter is not a separate research endpoint. The sources contain no placeholder proofs or new axiom declarations.
