# PaperCarryCentralizer
**LEAN-VERIFIED:** for every radix b >= 2, the universal letterwise carry-column intertwining is exactly identity or simultaneous coefficient, digit and carry complement.
**LEAN-VERIFIED:** arbitrary-length complement commutes with the existing `Agent120.Neutral.norm` precisely when the incoming and outgoing carries are flipped.
**LEAN-VERIFIED:** preserving the physical zero incoming carry forces the identity; coefficient complement requires incoming carry one.
**LEAN-VERIFIED:** a canonical decimal digit permutation commuting with ordinary numeric reverse-add is identity; composing one with reversal never commutes.
**LEAN-VERIFIED:** no positive decimal-place scaling or nonzero eventual additive translation commutes; exact nine-complement counterexample.
Source paper: `calculation/digit-carry/carries/automorphisms-and-root-rigidity/proof.md`, column, word, physical-port and global digit-permutation claims; original note `results/digit-carry/symmetry/alphabet-carry-centralizer.md`.
Code: `lean/P196/DigitCarry/Normalization/CarryCentralizer/{Classification,Words,OrdinarySymmetries,Translations}.lean`; endpoints and scope: `lean/registry.d/digit-carry/normalization/carry-centralizer/CarryCentralizer.json`.
The state-dependent p8 rigidity result is a separate claim. No decimal Lychrel certificate is claimed.
