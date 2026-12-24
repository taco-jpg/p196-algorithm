# Minimal third-zero / odd-fourth source bundle

Status: SOURCE_ONLY_PENDING_HOSTED_GATE. No local Lean/native process or new mathematical query occurred.

## New modules and gate order

1. P196.N228ClosingPair1816.FiniteTailCarry imports only the existing SevenFrameLiteralBridge foundation. It extracts the exact uncompiled general theorem even_zero_low_high_one_tail from the frozen TailCarry source, with declaration and proof bytes unchanged. The original source is retained in originals/.
2. P196.N228ClosingPair1816.ThirdZero imports the accepted Core. It qualifies exactly one ambiguous Frame annotation and adds the previously reviewed explicit carry0/1 split in phase74_zero_tail. All public statements remain unchanged. Qualification-only and carry-case diffs are separate.
3. P196.N228ClosingPair1816.OddFourthBound is byte-identical to frozen source1f8e43a3. Its existing PeriodicAdapter foundation is retained.
4. P196.N228ClosingPair1816.OddFourthStrict changes only its second import from TailCarry to FiniteTailCarry. Every declaration and proof body remains byte-identical to the frozen strict source0efb0b68.

The selected import closure contains no TailCarry, FifthBound, RootCompatibility, or FourthBound draft consumers. Do not import the preserved original TailCarry alongside FiniteTailCarry: both contain the same theorem declaration; the original is provenance, not a second gate input.

## Endpoints

The weak endpoint first228_zero_odd_fourth_tail gives an actual T=e::f::R with e<=2*a+1 or e=9 for original First228 roots18,16,0,2*a+1. The strict endpoint first228_zero_odd_fourth_tail_strict improves the bound to e<=2*a or e=9, with the same arbitrary finite tail and actual227-to0 closure. There is no width premise or width cap.

## Provenance and verification

manifest.json binds all four selected files, original extraction source, exact theorem block, and preservation assertions. import_closure.json records every transitive P196 source and its hash, including existing foundations recovered from prior hosted gates. This is a static source inventory, not a claim that the new modules have passed a compiler or kernel audit. Existing accepted foundation objects must be reused by the parent gate. No obsolete third-nine consumer is needed by this packet.

The complementary even-fourth idea is saved separately in ../even_fourth/PRELIMINARY_ARGUMENT.md and EvenFourthTargets.lean.txt. It has no proved endpoint and is outside this gate.
