# Physical local-alias repair after actual run 51686603777

Status: source repair only; no new Lean acceptance is claimed.

The complete original failed run is retained at 5b19e652f7682fc95c04b2b1c502eddb275e174a, evidence/run-51686603777-1. Its Scalar2 module passed strict compilation, replay of the same object, and both expanded type/axiom audits. Future2 remains accepted from original run 51685272827 and was reused. The physical build alone failed at original lines 324 and 329; its raw compiler log SHA256 is 78ca45bdddf92d494250e910d4a716cc0c5711f937324a62f914330733ba6502.

The physical source differs from the original 2002f541adefe0cb871591e1fb0f3c21c42ba5a7 source only by these two inserted proof-local lines:

```lean
    change U 4 ≤ U 3 + 1 at hIncomingUpper
      change Q U L 3 ∈ [2,7,8,9,11,16,17,18] at hs
```

Each aligns a definitionally equal actual column word with the existing local `let U := columnSum e L` before arithmetic normalization. No equation, history binding, premise, conclusion, public declaration, or imported expanded audit changes. Removing the two inserted lines reproduces the original physical source byte for byte.

The sole endpoint remains `P196.Actual196NongrowthAdjacency.OuterElevenNeighborFifth.canonical_successor_two_neighbor_fifth_ranges`, with the original positive canonical predecessor, exact 0001000 carries, same eighth-output palindrome, and U3=10 or 11. It concludes width at least eight and the corresponding U4 ranges 1..9 or 4..11.

The repaired source has 16284 UTF-8 bytes, SHA256 194d5e487c9d20ae6e8182cc301ec69e50739765ce0e3a2bcafc96899efbec58. The original 1615-byte expanded audit has SHA256 0ad9317f71de18d9c6b098c38d969b4670d455b06d15d9bbf7c1e3fc3d49ba6e.

The remaining finite retry must reuse the genuine Scalar object (6791336 bytes, SHA256 092095755714d74f6b6ca8185198b0f79c43c161adae7a16d3d4fa196755306b), genuine Future object (1138032 bytes, SHA256 7dffe5d60dfe58accbf43d1e565c3037f7853c7c70beec22ba6de28f3491756b), their original successful raw stages, and all 24 original imports / 108 generated files. Only the physical module needs a fresh strict build, SAME-object replay, and one full-type audit. The original cohort scope remains three modules and five endpoints.
