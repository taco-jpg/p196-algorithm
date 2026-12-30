# Testing rules that count adjacent pair sums

Decimal 196 remains undecided. The two [exclusion proofs](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts/Boolean.lean) concern the information a successful rule must retain. They do not give a passing automaton.

## Two restrictions on any invariant

Read the sums of opposite digits from the outside inward. Record the exact number of pairs and the center coefficient, including its absence. Also record the first and last E pair sums in order. For each ordered pair of neighboring sums, count every occurrence separately by starting position modulo P, starting at position zero. Counts have no cap. Add the symmetric column value modulo M and the list of H forbidden-word flags, beginning with the current word.

| Rule | E | P | M | H | Exchanges | Additions from the final substitute to its first palindrome |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [PhaseFour](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts/PhaseFour.lean) | 4 | 4 | 9,999 | 20 | 10 | 21 |
| [EightEnds](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts/EightEnds.lean) | 8 | 1 | 9 | 27 | 8 | 28 |

For each row separately, no function of all the recorded information can accept the seed, exclude every forbidden word and be closed under the actual update on admissible accepted words. This applies even to arbitrary predicates without a finite-state restriction. The [definitions](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts/LocalCounts.lean) specify what is held equal. The first rule may treat the four position classes differently. The second rule counts adjacent pairs across the whole word. These are separate exclusions. A rule combining all information from both rows is outside the claim.

The flags test the original two forbidden patterns. For a folded word obtained from an ordinary integer, the first flag concerns the integer produced by the next addition. Each of the H flags is false on both sides of every exchange in the indicated proof. The residue is also taken on the column value, which is the result of the next addition.

## How the contradiction works

Both proofs follow the actual orbit from 196 up to time 95. Assume an invariant accepts every word with the same record as an accepted one. At an exchange, the proof checks admissibility of both words and equality of every item in that record. The new word must therefore be accepted. Between exchanges, closure forces the ordinary arithmetic successors to be accepted. After the final exchange, those successors reach a forbidden word. Safety gives the contradiction.

The alternative paths diverge from the actual orbit at the first exchange. No palindrome on either alternative path is asserted to occur on the actual trajectory of 196. The guards on the final exchanges also explain why a quick finite test would miss the failure. For the first rule the palindrome comes on addition 21, just beyond the 20 flags. For the second it comes on addition 28.

The [Boolean wrapper](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts/Boolean.lean) transfers both results to the literal four-part checker. The proof checks concrete records with list permutation, actual modular arithmetic and the existing full-word update. It does not trust the C++ search or Python generator. Ordinary decimal replay and the six external filter tables are separate computational checks.

## Search and replay

[records.json](records.json) retains the lines of all 83 search logs and the three pilot runs. The pilot enumerates trails of a directed adjacency multigraph and retains only the final exchange. Its isolated outputs have no claim of a complete path. The subsequent [search](search.cpp) saves complete histories. [verify.py](verify.py) independently realizes each exchange as a pair of decimal inputs and checks the required equalities and arithmetic by decimal digit reversal. [replay.log](replay.log) records the 26 complete contradictions with 128 exchanges in total. Thirty trials reached their generation limit. The remaining 27 ended at their time-index bound without a hit. All 57 are inconclusive.

Run here with Linux, Bash, Python 3.12 and NumPy. Full replay also uses GCC 14.2 with C++20 and GNU xargs. Use an ordinary Python interpreter with assertions enabled. The script creates a temporary directory.

```bash
bash run.sh
bash run.sh full
```

The first command checks all recorded paths, rebuilds the Lean data and compares the generated sources. The second repeats the searches first. The archive parts one directory up provide the six minimized safety tables and the shared C++ headers. At the repository root the affected Lean files can be verified against the parent commit with Lean 4.19.0 and the official kernel checker available.

```bash
python3 tools/verify.py --changed 1361d01153783a51a8abc5dbb9af9016a601ef12
```

### Finite search limits

A name K-E-P-F.log records the length of the counted blocks, the number of exact pair sums retained at each end, the period of the positions and the number of minimized filter states also held fixed. Every complete hit has K equal to two. The filter-state check is additional computational evidence. The two Lean theorems instead check the stated sequences of forbidden flags directly.

[grid.sh](grid.sh) lists 27 configurations through index 240 with 350,000 generated exchanges allowed, beam width 1,200 and forbidden offsets zero through 48. [wider.sh](wider.sh) lists 56 configurations through index 210 with 75,000 generated exchanges allowed, beam width 400 and offsets zero through 54. The search exchanges paths between equal contexts of length K minus one, with congruent cut positions. It tests the resulting words, retaining distinct successors. The ranking favors fewer sums above nine over the next eight sampled words. This sampling is incomplete.

Each log begins with the outcome, number generated, number passing the optional filter tests, final search index and number pruned by the beam. A complete hit also gives the final forbidden offset, followed by the exchange times and two words per exchange. Each lowercase letter a through s encodes a pair sum from zero through eighteen. The final A denotes no center. B through K encode center digits zero through nine. The offset is one less than the number of additions to the first palindrome. The pilot runs use protection widths zero through two, indices zero through 130, offset limit 50 and at most 300,000 trials apiece.
