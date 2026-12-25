# Original31 eight-ten-twelve predecessor history

Status: complete source with independent source/math/API review PASS. Compilation, official replay 和 endpoint audit remain pending.

The endpoint `caps_phase31_eight_ten_twelve_history` in `P196.W20ScalarT240.Terminal31EightTenTwelveHistory` assumes original caps 和 actual31.take3=[8,10,12], independently at offsets0/80/160. It derives the SAME actual30.take3=[15,4,8], actual29.take3=[17,11,13] 和 actual highCarry29(3)=1.

Four symbolic local cases remain explicit before elimination. Actual moving28 gives third29≥8 when second29=16 和 third29≤14 when second29=11. Those bounds remove third29=3 和18 respectively. The new actual29 zero-carry obstruction removes [17,16,8] with its actual depth3 carry0. The surviving case has the exact depth3 carry1.

Eleven private helper declarations are exact credited copies; three new private lemmas specialize the original coordinates. Four direct imports are accepted foundations. The direct dependency `P196.W20ScalarT240.Terminal29SixteenEightZeroCut` has independent source/math/API review PASS 和 remains uncompiled/unreplayed; no canonical credit is assigned to either new module.

Exact source: Git blob `d1d853d7b6fc623d70bd2acf9b286d0d6d710afa`, SHA256 `7954331986c99d9c9844dfe564b7327a6999ce8ed8298a628168c275e5c17fd4`, 14851 bytes. No additional width or chosen-inlet premise is introduced. This necessary history is not a realizability claim or a complete exclusion of actual31 [8,10,12]. No compiler, checker, replay, census, solver, cache, ledger or ref operation occurred.

Independent review: Git blob `d037779bb520bf586b1fce7b9ac7bc0681508825`, SHA256 `839d1c1dca3be02419e919787c11a65b725c2e27ad93f5cbc1935b51663d66c2`, 5845 bytes. All eleven exact helper copies, three new private proofs, four local cases 和 SAME-row physical adapter were checked. The source remains uncompiled 和 unreplayed.
