# Observed Entry proof repair

The failed source is 41bdc6410637cb0818d6a4e754ab25b649a39da9. The successor is c192952d18504d5f0b67d57a79d69facdb373434. All theorem statements remain exact.

The two prefix proofs use the same congrArg application. Their local hypotheses now state the reduced take/getD equality explicitly, so the existing take_getD rewrite has its exact syntactic target.

The Run relation supplies Column at indices 2 and 3. Under 4 ≤ width, both calls are legal. The new expected types reduce 2+1 to 3, 3+1 to 4, 2-1 to 1, and 3-1 to 2 before the hypotheses are destructured. These are definitional conversions; no premise is added.

The unchanged arithmetic uses binary loB/hiB bounds. If B[2]=8, loB at cut3 is zero. An emitted C[2]=18 forces the preceding reverse digit to be9 and hiB at cut3 to be1. With B[3]≤18, the same emission forces B[3]=9. The next low carry is zero, the next high carry is1, and the retained reverse digit is zero. If B[2]=17, the preceding reverse digit is at most8, so the emitted value is at most17, contradicting18.

The final theorem is byte-exact. It combines those cut4 values with the unchanged generic persistent-trap theorem to show the high C carry at trace4 is zero. The same base, width, words, and trace are preserved throughout.

The original process failed and printed sorryAx dependencies. The successor has only source/static verification; it has not been compiled. The two exact imported subjects passed their original processes, but their object reuse remains subject to Runtime's custody and raw verification.
