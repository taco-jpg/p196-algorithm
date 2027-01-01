# Simultaneous triple-stock boundary common future

Original decimal reverse-add, Lean 4.19.0. Exact native sources independently recompiled with warnings as errors and replayed with official lean4checker, standard axioms only:
- P53TripleContactAlias.lean: `4a290cbec2fae815262127c7f439a38cab084deb`
- P53TripleContactAliasShape.lean: `49955bacd852782c19917aac0b7f3a05b2704f59`
- P53TripleContactAliasHit.lean: `6b34eee9271b6d9111c9c848b4c03fdbdb683b07`

For every (v,w,k\geq 0), target A=P53PureDoubleSplit phase zero with parameters (0,v,0,w,0,k), the theorem boundary_descent gives a genuine positive source C with width 688+2(v+w+k), four decimal digits fewer than A. The true 18-clock folded output equals A phase3, with odd center 18, and the next decimal value is precisely A iteration4. Every earlier source row is nonpalindromic by an odd ordinary coefficient. A finite first palindrome hit H for A gives the exact first hit H+15 for C. The three surviving repeat cuts are 112,225,339 and their physical self-loops are checked through all phases. No lower reserve assumption. The new rank3 source differs from the target schema, and no recursive common-future descent or decimal Lychrel seed has been established.

Replay with P53PureDoubleSplit.lean (4e72bb7576c9309509328a6259682b77e25ebdc3), FoldedAliasHitTime.lean (47bcc6c4c5095f670ff30669294b31403e02fd0d), MultiwallCutMacro.lean (68c422c70fd640346ec6eb57060d3cf16dd856ec), NeutralSwitchNumeric.lean (99ed879b5ea6a13608380753a88d0839555d5233), and their exact original imports. Compile contact, shape, hit in dependency order; use LEAN_PATH accordingly.
