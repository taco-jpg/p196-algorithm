# Adjacent swaps and affine transition searches

Decimal 196 remains undecided. The [Lean theorem](../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentSwaps/All.lean) proves that every machine passing the literal Boolean checker has noncommuting transitions for each of 43 specified unordered pairs of input letters. Each letter is the sum of two opposite digits in a folded input. The additional search below refutes every final-state assignment for 1,632 explicitly tested transition tables.

## Noncommuting transitions

Suppose a folded input from the actual trajectory has neighboring letters (a,b). Swap them, preserving the rest of the word and the center. If the new word reaches a palindrome after further reverse-add steps, its prefix through the swap must end in a different machine state. Otherwise both full inputs would have the same decision, but the original is forced by closure and the substitute is forbidden by safety and closure. The theorem certifies failure to commute at the specific state after reading the unchanged prefix, a stronger conclusion than failure to commute at some unspecified state.

For example, both orders of letters 6 and 13 are admissible two-pair words with no center. The original at time 2 encodes the number 1675, and the swapped version can be realized by 9604. Its first palindrome occurs after three additions. The verified edges include all six pairs between letters 1, 4, 7 and 14. In particular, the four transition functions must be distinct. The bounds on the evidence do not constrain pairs absent from the list.

The search tested time indices 0 through 500, skipping identical letters, invalid leading zero and pairs with an already recorded witness. The test looked for the first forbidden word at offsets zero through 80 from each substitute. It tried 18,229 substitutions and found 43 distinct pairs. Each stored successful case is at or before time 95. Each line records the sorted letters, time index (with 196 at time zero), position of the swap starting at zero, first forbidden offset and two folded words. Lowercase letters a through s encode sums zero through eighteen. A terminal A means no center, while B through K encode center digits zero through nine. A forbidden offset of (d) means (d+1) additions to the first palindrome.

## Affine transitions with a safety filter

For a specified modulus (m), the component state lies in ({0,ldots,m-1}). Start at zero and, on letter (x), take the next state (a_xs+b_xmod m). The six exact coefficient rules are in [affine.cpp](affine.cpp), with four shifts each. Unlike a single rolling residue with a constant multiplier, each rule changes the multiplier with the input letter. The moduli and coefficients allow noninjective transitions. Each rule, shift and modulus is tested with no added filter and again with each of the exact one-, two- and three-step safety filters as a product. All final decisions on the reachable product states are free. No candidate passes. The largest particular table has 211,461 reachable states. This is a table size, not a general state-count bound.

The search starts from actual times zero through 650. It enumerates forbidden witnesses through three folded pairs and offset 96, and it can add up to 200 new successor implications at a time from the synchronized carry product, with a cap of 400,000 visited product vertices per call. The logged cases all have explicit terminal contradictions by a single exchange. A limit or an exhausted sample without a witness would remain inconclusive. Independently, the Python replay shows that in every case the exact affine state, the saved filter state if present and the center agree between an actual orbit input and a terminating input. This checks the exclusion without using the transition-product search as an oracle.

Each line of the affine log gives the modulus, coefficient family, shift, filter depth (zero means none), number of table states, time index, forbidden offset and substitute. The format permits chains of substitutes, but the current logs use only one per case.

## Replay

Run with Bash, Python 3.12, NumPy and GCC with C++20.

```bash
bash run.sh
bash run.sh full
```

The first option verifies all published contradictions and regenerates the exact Lean witness sources. The second also repeats the searches and compares both output files. The archive parts in the parent directory supply the filter tables and C++ support. The Lean proofs use the canonical full-word update and previously verified actual orbit through time 95. They do not use either C++ result as an axiom.

At the repository root, use the pinned Lean 4.19.0 compiler and official checker for the affected sources.

```bash
python3 tools/verify.py --changed 00387c0b14a08ff260bb2c484209da84e61c1172
```

The next experiment can use the 43 inequalities directly when choosing transition rows. State-dependent transitions that retain the context of earlier swaps remain open. A candidate requires a full safety and closure certificate as well as the actual seed.
