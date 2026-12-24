# Narrow five-step escape observation

Status: computational readback 和 paper composition only. The accompanying finite Lean checker is uncompiled, excluded from the verified source tree. It contains no placeholder proof, but no compilation or ordinary theorem is claimed.

Input: the existing saved 2048-node diagnostic (uncompressed SHA256 `91dc64b4eda7a732269707dfca80d4efe82c9a68c1222b293106ab0cea69ba85`), witness blob `d0eca3df819a3e40e421a2c0b73c78ce3eb04130`. No graph expansion or new census was run.

Write `F_p(v,w) := (cap p).take 35 ++ [v,w]`. The exact saved route is:

1. Node815: `F_4(16,18)`.
2. Node884: `F_5(13,16)`, for either inward bit.
3. Nodes955/956: `F_6(8,13+b)`, where b is the actual inward bit at the preceding cut.
4. Nodes979/980: `F_7(9,12+b)`, for either further inward bit.
5. Node1045: `(cap 0).take 34 ++ [18,9]`, as a prefix for either inward bit.

Thus the first defect moves from index35 to index34 at the fourth edge from node815. The target coefficient18 differs from cap0's coefficient17 at index34; the preceding34 coefficients match exactly.

Node815 is the row9/old-inlet0 exit from the saved24-cycle. A coherent38-cell source `row9 ++ [x]` with `x≤8` forces this old inlet to0 for both new-cut bits, since `x+h≤9`. Therefore this particular source-prefix family has the displayed target after five ordinary steps.

The paper ordinary composition uses `PrefixStep` for the first, second, fourth, 和 fifth edges. At the branching third edge, `branch_factorization` selects the actual b from the whole center. The final prefix is common to both b values. `word_iter_actual` would preserve the same ordinary starting number. The actual full38-cell source frame supplies the required half-word fit.

This is conditional progress for one exit family. Other exits were not shown to enter it. Every immediate wrong-port exit still has first defect35; index1 can reenter cycle row10. Consequently this observation supplies no universal post-contact drift invariant.

The complete finite obligations are preserved in `FiveStepEscapeDraft.lean`; the actual ordinary composition remains an explicit unformalized obligation. The stronger Union result is prioritized for the verified build.
