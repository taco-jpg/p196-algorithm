> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECRightPrefixThree/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Three-cell physical prefix relation for RIGHT caps

The local theorem `N76RightPrefixThree.accepted_right_local3_edge` is accepted by strict Lean 4.19 compilation and official replay of the same object. It extracts a coherent relation for the first three free coefficients from a complete physical accepted right edge, retaining the actual omitted-suffix reverse carry.

The stationary case uses the five-cell source prefix `[u,u,a,b,q]`, crops two collar cells, and takes the reverse carry from the actual tail `e::T`. The moving case uses `[u,u,a,b,q,e]`, crops three collar cells, and takes the reverse carry from the actual tail `T`. The fourth source coefficient is retained exactly when the moving geometry needs it. Source and target remain the original words.

The relation explicitly retains the previous two-cell `LocalEdge` conjunct. Its proof calls the existing `accepted_right_local_edge` theorem and the existing `RenewalPrefixBarrier.take_window_prefix` theorem. The prior defect-front work is credited at issue476#8020332824 and issue476#8022066927. No normalization-prefix proof was copied or regenerated.

The theorem is a necessary finite-prefix relaxation. This package makes no suffix-realizability converse, accepted cap witness, graph census, or P196 exclusion claim. The separate original228 orbit application is outside this package.

## Actual acceptance

- Source: `7d2475fa42601d1365f496fbc320cd058d9826beeffce2ee10b8f4ebccf64351`.
- Object before and after replay: `99b3a983abf2523f6f7128f26e4b4a7be8f07aa6adb45d10580ac51e1a45ab4a`.
- Actual report: `51580799a4b83deb2e73df3081e99fadff01c6660f2ef36e6b9140ea3d43debc`.
- Strict compile: native exit0, 12.390948376 seconds.
- Official same-object replay: native exit0, 4.01768855 seconds.
- Sole endpoint axioms: `propext`, `Quot.sound`.
- All107 prior source/object pairs stayed unchanged; zero dependency rebuilds.

The original `ff75554c` attempt returned compiler exit1 at two unreduced lambda rewrites. Its exact diagnostics and source are retained. The selected proof-only repair inserts `dsimp only at ht` before those two rewrites; all definitions, the public statement, imports and resource controls stay unchanged.

## Persistent evidence

[RightPrefixThree.lean.txt](RightPrefixThree.lean.txt) is the exact accepted source snapshot. The [text evidence archive](text_evidence.zip) retains the nine original handoff byte streams, including the source, both attempt reports, the failed compiler log, the exact proof repair, the object recovery representation, and the original README. It also retains the hash-verified inverse reconstruction of the failed source. Its manifest records every original Git blob, byte count, and SHA-256 digest.

The archive SHA-256 is `88242f7aa53af7f996e171339887219b6a9cf8fe080b3969e44eb242a7d5dcda`. The complete accepted import closure and both attempt histories remain in [P196_RightPrefixThree_Accepted_MinimalClosure.tar.gz](https://chatgpt.com/library?file_id=libfile_5d97b76a4b08819198e004e4e37e3a52&account_id=personal), version0, archive SHA-256 `9c14903db603f057200df1a9b6f6807c458b57829a767aeb8d4a50f46a0d4ad3`.

This report preserves standalone acceptance. It does not activate a new canonical Lean module or claim a fresh whole-repository proof gate.
