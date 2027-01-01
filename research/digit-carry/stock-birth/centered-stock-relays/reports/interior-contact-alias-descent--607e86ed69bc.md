# Interior stock collapse and narrower common-future sources

Original decimal reverse-add, Lean 4.19.0. These exact source blobs were independently recompiled with warnings as errors and replayed with official lean4checker, standard axioms only:
- P53InteriorContactAlias.lean: `ebd966ee536c5f551a734c652b5a56a3ec1545d0`
- P53InteriorContactAliasShape.lean: `3d365a45f2b28ab6f9504f0d5cd7924f90cc2412`
- FoldedAliasHitTime.lean: `47bcc6c4c5095f670ff30669294b31403e02fd0d`
- P53InteriorContactAliasHit.lean: `e901148dd98bd9f62bd9a7319ff7971a6a4da160`

For the six-stock P53PureDoubleSplit phase-zero target with the third variable stock parameter zero, other five parameters at least 20, there is a genuine source of four fewer decimal digits whose nineteenth original iteration equals the target's fourth. Every source row before coalescence is nonpalindromic (an odd ordinary raw coefficient), and each first palindrome time H of the target gives an exact first palindrome time H+15 of the narrower source. There are no added carry or terminal assumptions. The source is a different schema; no recursive closure, no proof of a Lychrel number.

Replay using original modules and exact sources at:
- P53PureDoubleSplit.lean `4e72bb7576c9309509328a6259682b77e25ebdc3` (this directory).
- MultiwallCutMacro.lean `68c422c70fd640346ec6eb57060d3cf16dd856ec` (original split multiwall dependency).
- NeutralSwitchNumeric.lean `99ed879b5ea6a13608380753a88d0839555d5233` (original numeric bridge).
Compile contact, shape, FoldedAliasHitTime, hit in this dependency order, with the original transitive imports in LEAN_PATH. Replay each resulting module with the official checker.
