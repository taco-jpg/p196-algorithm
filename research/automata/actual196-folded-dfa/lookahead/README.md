# Testing folded safety monitors through 18 steps

**COMPUTED. Decimal 196 remains undecided.** The 18-step construction cannot be repaired by changing its accepting states. The obstruction persists when a rule keeps all 18 of the specified monitor states at once, plus the center slot and the pair count modulo 909. A general automaton could distinguish the inputs in other ways.

## A collision with 32 distinct alternatives

Let time zero denote 196. Its actual input at time 4,381 has 1,833 decimal digits, with 916 opposite pairs and a zero center. The search found 32 distinct lists of seven pair sums with a zero center that produce exactly the same 18 monitor states. The difference of the pair counts is 909. Each alternative first yields a palindrome after 29 additions. The 32 examples belong to this experiment alone.

For example, the 15-digit integer 700000004453829 has pair sums [16, 2, 8, 3, 5, 4, 4] and center zero. Its first palindrome is 897834774354585453477438798. This is a different starting integer from 196. A safe invariant containing 196 and closed under reverse-add must accept the actual time-4,381 input and reject this 15-digit one. The [replay](replay.py) verifies both histories by decimal arithmetic.

## Which states are compared

Read pair sums from the outside inward. For depths one through six, use the exact saved state in each of the six minimized filters from round 2. For depth h above six, form a new state from the following data for a pair prefix p.

1. Record the immediate safety state of p, using the original five-state machine including its invalid sink.
2. Compute low-side digits from the outside inward with initial carry zero. Record the final carry.
3. For each of the two possible inward boundary carries, normalize the high side from the inside outward. In the overflow case, prepend 1 and retain the displaced digit separately. In the other case the delay is absent. Add the aligned high and low digits to form the output pair prefix.
4. Record both delays and the two depth h minus one states on those two output prefixes.

This is the raw reachable preimage construction, with no further minimization above depth six. The comparison uses complete nested equality. The C++ index prunes comparisons by following particular carry choices. A hash match never suffices to establish equality. The Python replay instead evaluates the two directional decimal polynomials with integer arithmetic and checks both branches recursively. It reuses the same six published base tables. The computation tests individual states on demand and never constructs the full depth-18 table.

Every accepted word must be safe and must lead to another accepted word. The checker in the [original Lean module](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean) supplies this implication. Once a pair of inputs with the same terminal information requires opposite decisions, every reassignment of that information fails. The new numerical histories and the state comparisons are computational evidence. The [separate Lean proof](../../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Separation.lean) covers the earlier time-62 example.

## Bounds and replay

Run from this directory with Bash, Python 3.12 and NumPy. Full replay also needs GCC with C++20 and OpenMP. Both commands create a fresh temporary directory. The first checks every saved collision. The second repeats the searches and compares the exact output streams before doing the same independent replay.

```bash
bash run.sh
bash run.sh full
```

| Stream | Last orbit index | Pair count of alternatives | Tested depths | Output cap per depth |
| --- | ---: | ---: | ---: | ---: |
| lazy.out | 600 | 1 to 3 | 7 to 14 | 10 |
| larger.out | 1,200 | 1 to 4 | 7 to 17 | 10 |
| indexed.out | 2,500 | 1 to 5 | 11 to 19 | 3 |
| out5 | 3,600 | 5 | 14 to 23 | None |
| out6 | 3,600 | 6 | 14 to 23 | None |
| out7 | 5,100 | 7 | 16 to 26 | None |

All alternative prefixes begin with a positive pair sum. Later sums lie in 0 through 18. The center slot is taken from the orbit input. The first three scans test for a forbidden word at offsets 0 through 85 from the alternative. The last three use offsets 0 through 95. Failure to find a collision is inconclusive. No claim is made about depths above 18 or arbitrary rules for a fixed lookahead.

Each output line gives the depth, orbit index, folded alternative and offset to the first forbidden word. The first three streams also give the prefix enumeration position. Offset 28 means 29 reverse-add operations. The [report](report.log) summarizes 1,151 records, including 1,145 distinct tuples of the first four fields. All 1,145 also agree at every shallower level. The count measures forced errors. Multiple errors can concern one automaton.
