# Distinguishing 45 short word actions

The scan found 45 words of length at most two, including the empty word, whose actions on the states of any passing actual-196 machine must be pairwise distinct. This packet independently replays 990 finite arithmetic witnesses. They quantify over equality of functions on states, so the 45 actions can be distinguished at different input states. The separate total state lower bound remains 45.

If two words act as the same function, exchanging them inside any accepted word preserves the final state and center. Each witness starts with an actual orbit word, exchanges one short word for the other and follows reverse-and-add to a palindrome. Therefore the two words cannot act identically. The logical substitution principle is the same one proved for [earlier action comparisons](../../../../lean/P196/Automata/Actual196/FoldedDFA/TransitionActions/Core.lean). This packet audits the new arithmetic traces in Python.

The search enumerates the 381 words of lengths zero through two. It tests both replacement directions on all occurrences through actual index 95, preserving the outside parts of the folded input and center. It looks ahead through forbidden offset 55. The recorded witnessed graph has 24,316 edges. The clique program selects 45 words with an explicit witness for each of their 990 pairs. The graph bounds only this finite scan. A different family of witnesses could yield more distinct word actions.

Use Bash, Python 3.12 and NumPy for replay. The full scan also needs C++20 and OpenMP.

```bash
bash run.sh
bash run.sh scan
```
