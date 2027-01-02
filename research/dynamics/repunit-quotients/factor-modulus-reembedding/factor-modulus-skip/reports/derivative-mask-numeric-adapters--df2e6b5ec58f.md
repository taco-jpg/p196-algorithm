# Original numeric derivative-mask and Q contact adapters

The following Lean 4.19 modules were independently compiled in strict mode and replayed by the official kernel checker.

- `DerivativeNumericAdapter.lean` (95a8ff78433a9b32dcbf7f857ce1b8501fb08a8d): balanced actual reverse-add for variable run masks; a palindromic-mask/repdigit-cap specialization; the cyclotomic common-next identity under exact coefficient and mask hypotheses.
- `DerivativeUpperContact.lean` (2d90130b3416e2b01b347ff868c2b9ffcd80824b): actual overlapping upper stock and padded inner product reversal, not formal reversal of a fictitious separated numeral.
- `GeneralizedQNumeric.lean` (ee97aced439b0a007f50f16cbe912b273a7a54e8): the true second N step at the upper-stock contact, and Q common-next with shifted mask. The latter derives its reflected mask scaling from the old palindrome and the exact change of mask width. Safe component membership requires the actual nonpalindrome hypotheses.

Dependencies: `RunDerivativeOracle.lean`, `MixedWidthSignedOracle.lean`, original compressed-rank decimal helpers and `P196.Foundations.SafeComponent`. Compile these checkpoint-local modules in order with the repo original Lean environment. The ten reported endpoints use only propext and Quot.sound (the component-only wrappers are axiom-free).

These are exact numeric adapters to the source and coefficient grammar of the Q/cyclotomic mask packet. Run bounds, actual mask identities, and coefficient equations are explicit hypotheses. They do not themselves establish that a particular regular source family closes recursively, nor assert any Lychrel number.
