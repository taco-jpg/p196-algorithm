# Pending complete twelve-growth control — source recovery

The exact control seed is `2000092000001350099996889`. Its ordinary orbit reaches its first palindrome at step 13, with twelve-row clock `100100011000` 和 one final palindrome-step carry 1. Its source centre coefficient is 2, 和 its final prepalindrome coefficient word is `B10 ++ [0] ++ B10`.

Both complete Lean sources were reconstructed after an executor replacement 和 matched their previously recorded SHA-256 digests exactly: control `5a73bfc5…` (14 public endpoints), target split `6a7eebec…` (2 public endpoints). No new search, Lean compilation, or kernel replay was used to recover these sources. All statements remain pending native verification. The control reuses named old W3 guard results 和 the accepted BNine guard proofs rather than rechecking that old invariant.

The control misses two actual196 conditions: its original source is 1 modulo 11, 和 its zero-run length `m=10` is below the separately pending actual lower bound `m>=12`. No orbit196 membership, counterexample to P196, or proof of a twelve-growth exclusion is asserted.

The exact original fourteen decimal values are preserved as strings. All canonical rows, complete coefficient rows, full successor joins, original carries, source guards, modulo-11 residues, modulo-9 phase, 和 first-palindrome statements appear in the complete Lean source.

The new bounded diagnostic reached 16055 physical states 和 25526 edges before finding the control. Its open frontier had 6354 queued nodes, plus witness node 9700 awaiting ordinary expansion. The new compressed graph arrays were lost from `/tmp` before archive intake; they are NOT represented as preserved data in this checkpoint. The earlier complete 5000-state graph remains permanently available in parent `4aad29f124f0a72d2efb3ef76957e21420f7a920`. `RECOVERY_STATUS.json` distinguishes the recovered exact sources from the still-missing new graph arrays. Any later reconstruction must be identified separately.

The target-split source proves conditionally that source half-length `m+2` forces ordinary output `[11,11] ++ replicate m 0` 和 original centre-flush tail `[11,11]`. No thirteenth-row hypothesis was added. This publication changes no workflow or Git ref.
