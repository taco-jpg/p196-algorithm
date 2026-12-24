# Three complete controls attaining fourth coefficient sixteen

Computational status: all three literal ordinary trajectories verified. Formal status: SOURCE_ONLY_UNCOMPILED. The search stopped at its first qualifying control; the second 和 third controls were supplied explicitly by root, with no additional search. No Lean/checker invocation or gate was launched by this task.

## Original first-eight control

Seed `3999947710` first reaches a palindrome at time8: `799793397997`. The SAME rows at times0..4 have prefixes C=(3,10,16,16), D=(7,1,14), E=(14,3,9), F=(5,8,13), Q=(10,17,6). The source-time clock0..7 is `00101000`. The actual C carry at physical cut6 is1. Every displayed row is0 modulo11 和 nonzero modulo3.

| Time | Value | Width | Pair prefix | Fourth coefficient | mod11 | mod3 | Palindrome |
|---:|---:|---:|---|---:|---:|---:|---|
| 0 | 3999947710 | 10 | (3, 10, 16) | 16 | 0 | 1 | False |
| 1 | 4177447703 | 10 | (7, 1, 14) | 14 | 0 | 2 | False |
| 2 | 7254895417 | 10 | (14, 3, 9) | 9 | 0 | 1 | False |
| 3 | 14400879944 | 11 | (5, 8, 13) | 9 | 0 | 2 | False |
| 4 | 59398680385 | 11 | (10, 17, 6) | 9 | 0 | 1 | False |
| 5 | 117707369780 | 12 | (1, 9, 14) | 16 | 0 | 2 | False |
| 6 | 205671077491 | 12 | (3, 9, 9) | 13 | 0 | 1 | False |
| 7 | 400441253993 | 12 | (7, 9, 9) | 7 | 0 | 2 | False |
| 8 | 799793397997 | 12 | (14, 18, 18) | 14 | 0 | 1 | True |

Initial complete pair word: `[3,10,16,16,13,13,16,16,10,3]`.

## Separate two-predecessor control

Root supplied the actual chain `639964000 -> 640433936 -> 1279767982 -> 4177447703`. From its time3 onward, the numeric suffix is identical to the first control from time1. Its C row at time2 has the same complete pair word, while its canonical digits 和 ordinary value differ. Its first palindrome is at time10; its outgoing clock0..9 is `0100101000`.

| Time | Value | Width | First five pair coefficients | mod11 | mod3 |
|---:|---:|---:|---|---:|---:|
| 0 | 639964000 | 9 | (6, 3, 9, 13, 12) | 5 | 1 |
| 1 | 640433936 | 9 | (12, 7, 9, 7, 6) | 10 | 2 |
| 2 | 1279767982 | 10 | (3, 10, 16, 16, 13) | 9 | 1 |

The second endpoint explicitly records modulo11 residues `5,10,9,0,0,0,0,0,0,0,0`; every row is nonzero modulo3. It does not inherit the first control's all-row-zero11 condition. All three complete row/carry/residue datasets are in `controls.json`.

## Four actual ancestors with all-row zero11

Seed `1997890510` has four actual predecessor rows before C at time4. Its first palindrome is `7997928297997` at time12. The outgoing clock is `000100101000`. All thirteen rows are0 modulo11 和 nonzero modulo3. C has width11, fourth coefficient16, 和 actual inward carry at cut7 equal to1. This third control combines the ancestry 和 all-row residue properties within a single actual trajectory.

| Time | Value | Width | First four pair coefficients | Outgoing carry |
|---:|---:|---:|---|---:|
| 0 | 1997890510 | 10 | (1, 10, 14, 7) | 0 |
| 1 | 2148878501 | 10 | (3, 1, 9, 16) | 0 |
| 2 | 3207666913 | 10 | (6, 3, 9, 13) | 0 |
| 3 | 6404333936 | 10 | (12, 7, 9, 7) | 1 |
| 4 | 12797667982 | 11 | (3, 10, 16, 16) | 0 |
| 5 | 41774347703 | 11 | (7, 1, 14, 14) | 0 |
| 6 | 72548695417 | 11 | (14, 3, 9, 9) | 1 |
| 7 | 144008379944 | 12 | (5, 8, 13, 9) | 0 |
| 8 | 593982180385 | 12 | (10, 17, 6, 9) | 1 |
| 9 | 1177063469780 | 13 | (1, 9, 14, 16) | 0 |
| 10 | 2056707077491 | 13 | (3, 9, 9, 13) | 0 |
| 11 | 4004414153993 | 13 | (7, 9, 9, 7) | 0 |
| 12 | 7997928297997 | 13 | (14, 18, 18, 14) | 1 |

The four source pair words before C are `[1,10,14,7,17,17,7,14,10,1]`, `[3,1,9,16,15,15,16,9,1,3]`, `[6,3,9,13,12,12,13,9,3,6]`, 和 `[12,7,9,7,6,6,7,9,7,12]`. The final row's outgoing carry is outside the12-transition clock.

`four_ancestors_zero11_result.json` preserves root's original data. The intermediate supplied seed `6399844000` is retained in `joint_ancestry_residue_result.json` 和 checked by the private `joint_first_ten_check`; no fourth public endpoint was added.

## Meaning 和 finite scope

The original control attains C(3)=16 even with the specified local future, exact first hit, 和 all-nine-row modulo conditions. The second shows that two actual earlier predecessors can coexist with the same C pair word 和 complete future. The third retains four actual earlier predecessors simultaneously with all-thirteen-row zero11 和 nonzero3. These are local sharpness controls for the proposed fourth-column lower bound. Neither asserts membership in the196 orbit or a universal ancestry classification. The supplied Lean statements remain unaccepted until their separate gate succeeds.

The declared finite search covered possible widths8..15 but stopped after25 complete words: all1 word at width8, all10 at width9, 和 the first14 at width10. Only one candidate reached literal integer simulation. Widths11..15 were not visited. Each free mirrored coefficient ranged0..18; only an odd center was restricted to even coefficients. The filter used actual carry normalization, reflection at the new width, 和 actual emitted-digit palindrome tests before literal `n + int(str(n)[::-1])` simulation.

## Exact formalization

Module `P196.Prefix10176.FourthSixteenControl` imports only accepted `P196.Foundations.LychrelDigitSums`. It has exactly three public endpoints:

- `complete_first_eight_control`
- `complete_predecessor_first_ten_control`
- `complete_four_ancestor_first_twelve_control`

Each endpoint contains every literal transition, all original orbit equalities, full canonical representations, complete physical pair 和 carry tables, same-row prefixes, the actual clock, its own residue conditions, 和 the original first-palindrome assertion with every earlier time excluded. The nine original supporting endpoints were made private when the complete propositions were assembled. The predecessor tables share the verified literal suffix definitions while overriding the three distinct earlier digit/value rows.

`FourthSixteenControl.expected-audit.lean.txt` repeats all three complete propositions exactly 和 requests all three axiom lists. `build_control_sources.py` reproduces source 和 audit from `controls.json`; it runs no search or proof tool. All proof computation uses `decide +kernel`; remaining proof code consists of finite-index canonical wrappers, original-orbit rewrites, 和 conjunction assembly.

`search_control.py` 和 `search_result.json` preserve the original executed search unchanged. `SEARCH_REVIEW.md` 和 `search_review.json` independently review the search/data; their Lean remarks explicitly concern the earlier nine-endpoint draft. The two-endpoint review is pinned to its own source hashes. A subsequent additive review covers the third control. `extension-binding.json` records that the first two public statement/proof blocks remained byte-identical.
