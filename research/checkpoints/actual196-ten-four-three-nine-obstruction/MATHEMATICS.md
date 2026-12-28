# TenFourThreeNineObstruction

Status: SOURCE_ONLY_UNCOMPILED. The new module has not been executed by Lean. P196 remains unresolved.

## Statements

For any admissible input of width at least 4, emitted exterior columns [1,5,10] force the fourth emitted column to be at least 5. The actual-orbit transport assumes a canonical representation of orbit 196 k of width at least 5. A separate actual endpoint excludes exterior [10,4,3,9] at that width.

## Retained incoming histories

The [10,4,3,9] target forces a nongrowing input. A growing input would start [9,14,...]; its third emitted column has reflected contribution at least 4, contradicting 3.

The exact nongrowing predecessor histories are:

| Target exterior | SAME input exterior | Low carries 0..4 | Reflected carries L..L-4 |
| --- | --- | --- | --- |
| [10,4,3,9] | [5,2,1,9+5e] | [0,0,0,0,e] | [0,0,0,1,1] |
| [5,2,1,9+5e] | [2,11,0,4+3e] | [0,0,1,0,0] | [0,1,0,0,1-e] |
| [2,11,0,4+3e] | [1,5,10,1+2e] | [0,0,0,1,0] | [0,0,1,0,1-e] |

Here e is the first input's actual carry at index 4, with e <= 1. Both e values remain present. In particular, the first input's fourth column can be 9 or 14. The next two existing growing exclusions are reused literally from accepted Task42 helpers.

The actual endpoint obtains each row from canonical_exists through the existing actual_predecessor helper, retaining its complete pointwise nextColumns join. Each nongrowing nextWidth equality identifies the predecessor width with the same W. The clocks are k-1, (k-1)-1, and ((k-1)-1)-1; no local row is asserted to occur without its canonical actual predecessor.

## Terminal bound

Incoming [1,5,10] is growing. Literal accepted helpers give input exterior [10,4+9a,6+9b,...], with low carries 1,a,b 和 reflected bits a,b,c. Its fourth reflected remainder is (6+9b+c) mod 10, which is at least 5 for binary b,c. The other fourth remainder is nonnegative. Transporting this bound to the SAME terminal row gives 5 <= 1+2e <= 3, a contradiction.

## Dependencies and execution status

The only Lean imports are Foundation LychrelDigitSums 和 PrefixObstruction. Twenty utility/scalar declarations are copied byte-for-byte from the accepted current Task42 source; their donor credit is separate from this new work. The whole donor source SHA matches the ordinary ACCEPTED_TASK42 authority at d4647d321c6a3610e86044dc4cd0eb88052b145d. No prior scalar suite, native proof, original terminal, archive, or opaque object was rerun or acquired.

The imported audit expands all three public types with complete 7/8/9-argument calls. Actual Lean compilation 和 independent review of this new module remain required.
