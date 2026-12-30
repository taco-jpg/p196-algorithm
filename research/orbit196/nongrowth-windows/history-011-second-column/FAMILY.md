> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/FAMILY.md).

# The paired middle occurs at every even width from eight on

Let j≥3. Take width N=2j+2 and prescribe the mirrored digit sums R[i]=16 at i=j,j+1 and R[i]=9 elsewhere in the active row. There exists a positive canonical integer with these sums. For **every** such integer n, the first palindrome in its reverse-and-add orbit occurs at step five. This is an unbounded family for arbitrary starting integers. It does not establish that 196 or any of its iterates has these digit sums.

## Exact rows

Use zero-based indices and read the full rows by reflection. Entries such as 16 are single coefficients. In the table a block of length zero is empty.

| Row | Width | Left side through the center or the left of the center pair | Terminal carry |
| --- | --- | --- | --- |
| R | 2j+2 | j nines, then 16 | 1 |
| G | 2j+3 | 10, then j−1 nines, then 6,14 | 1 |
| E | 2j+4 | 1,0, then j−2 nines, then 16,11 | 0 |
| Q | 2j+4 | 2,1, then j−2 nines, then 13,4 | 0 |
| D | 2j+4 | 4,3, then j−2 nines, then 6,9 | all coefficients low |

The middle 14 of G is read once. All four maps are proved on the full active range. These rows attain the [paired-middle implication](MIDDLE.md), including the width-eight case j=3.

## Lean proof

The namespace prefix is `P196.Direct196Nongrowth`. Every module under P196/Direct196Nongrowth here ends in .lean.in to keep it out of the active build.

* `GrowingTenFamily.admissible_start`, `last_low`, `growth_head`, `trace_r`, `trace_g`, `trace_e`, `trace_q` and `terminal_carries` supply all four exact traces by the existing forward_trace_unique lemma.
* `GrowingTenFamilyMaps.map_RG`, `map_GE`, `map_EQ` and `map_QD` give the full images. The theorem `family_rows` attaches all admissibility and terminal low bounds by admissible_next and admissible_congr.
* `GrowingTenFamilyOrbit.first_five` transports a supplied canonical realization along the actual four maps with representation_next. A palindrome at time zero is excluded by odd outer sum 9. For each time one through four, its preceding row has a high entry and outer sum different from 11. The ordinary step_palindrome_iff then excludes these four times and gives the fifth hit from D. Finally `family_realized` obtains the starting integer from valid_word_realizable.

The three modules use the unchanged LychrelDigitSums provider. Its source blob on main at 21b0a49914020c33ad48952b4e40bec32a4de0bb is 8a865176625283648a8a20dd2411ed77670eb0a2, equal to the original pinned dependency. No extra arithmetic engine or unproved certificate is used.

## Reproduction

Use the isolated Lean 4.19.0 and lean4checker layout from [README](README.md). The immutable input manifests remain in logs. Place the three source and audit pairs at the displayed module paths with only the final .in stripped. Use fresh log tag names when rerunning in a directory that already contains recorded logs.

```sh
for action in compile replay audit
do
  python3 run.py GrowingTenFamily "$action" 02
done
for mod in GrowingTenFamilyMaps GrowingTenFamilyOrbit
do
  for action in compile replay audit
  do
    python3 run.py "$mod" "$action" 01
  done
done
```

The logs/GrowingTenFamily*.json files record exact commands, source and object digests, unchanged inputs, resource use, output and return codes. All nine checks above passed. The failure retained at GrowingTenFamily.compile.01 concerned simplification of the G[0] branch. The accepted version gives its condition explicitly.

| Module | Strict compile, seconds | Same-object replay, seconds | Imported audit, seconds | Public theorems |
| --- | --- | --- | --- | --- |
| GrowingTenFamily | 6.586 | 2.091 | 0.577 | 8 |
| GrowingTenFamilyMaps | 47.355 | 11.675 | 0.829 | 5 |
| GrowingTenFamilyOrbit | 1.266 | 0.559 | 0.789 | 2 |

The first four Family theorems listed above use propext and Quot.sound. The remaining eleven use only propext, Classical.choice and Quot.sound. The imported audits apply the exact theorem types, including all six inputs of first_five. The largest reported resident set among the accepted checks was 724352 KiB. Each stage ran separately in the shared single-module slot.
