# Exact physical converse of the overflow-frontier block language

## Result and scope

The new source P196.Actual196OverflowGrammarExact supplies the physical converse missing from the earlier Blocks source. For a complete genuinely admissible symmetric coefficient word q of width L,

    ZeroEleven (nextWidth q L) (nextColumns q L)
      iff Blocks (word q 0 L).

The right side means a complete factorization into:

- the one-column block [0];
- the three-column block [5,10,5];
- [5,15] ++ replicate m 9 ++ [15,5], with arbitrary m in each block.

The complete word, its symmetry, positive outer coefficient, digit bounds, and odd-centre admissibility are retained. Detached blocks do not suffice. No width bound, bound on m, or bound on the number of blocks is imposed.

The second public endpoint specializes this equivalence to the same actual canonical orbit. Given Canonical (orbit 196 k) d L, membership of the full word columnSum d L is equivalent to all four facts:

1. The addition at time k has no overflow.
2. Its computed output digits are a canonical representation of orbit 196 (k+1), still at width L.
3. The next addition, using those actual output digits, has overflow.
4. The actual integer orbit 196 (k+2) is palindromic.

The intermediate witness is output (columnSum d L). It is not a freely chosen integer or a digit realization selected independently of the original orbit.

## Physical converse

The proof starts from the already-defined seven-edge spatial walk. Its states are quiet, rise, hold, and fall. Their two ports are respectively (0,0), (0,1), (1,1), and (1,0).

| Source state | Coefficient | Target state | Low digit | Reflected digit | Folded output |
| --- | ---: | --- | ---: | ---: | ---: |
| quiet | 0 | quiet | 0 | 0 | 0 |
| quiet | 5 | rise | 5 | 6 | 11 |
| rise | 10 | fall | 0 | 0 | 0 |
| rise | 15 | hold | 5 | 6 | 11 |
| hold | 9 | hold | 0 | 0 | 0 |
| hold | 15 | fall | 6 | 5 | 11 |
| fall | 5 | quiet | 6 | 5 | 11 |

A deterministic trace reads the actual q_i at each position. A list induction proves that the supplied complete walk agrees with this trace at every index from0 throughL.

The decimal carry recurrence then proves, by induction on the same index, that the incoming trace port equals carry q i. This is an equality to the computed carry, not an existential choice of Boolean labels.

Reflection exchanges rise and fall while fixing quiet and hold. Every edge reverses under this exchange. The symmetry q_i = q_(L-1-i), the quiet endpoints, and determinism consequently identify the reversed trace with the same forward trace. This supplies the genuine reflected inlet used in each physical output column.

At the terminal index L, the trace is quiet because the complete word walk is closed. The proof does not read q L, does not assume a value of carry q (L+1), and does not interpret the terminal second port as that out-of-range carry. Its use is justified by reflection to the initial carry at index0.

Each of the seven local physical output sums is0 or11. Positive q0 excludes the quiet-zero first edge, forcing the outer sum11. The final quiet incoming port gives carry q L=0. Thus the entire computed next word has the required pattern.

## Existing authority used

The source imports only P196.Actual196OverflowBlocks. Its transitive project chain is Blocks -> Actual196OverflowImage -> Foundations.LychrelDigitSums -> Std.

The earlier Root review d40896ef2a1478077cc5a0a3775c0080a122efe0 covers the three earlier sources and their invoked foundation APIs. It does not review this new converse, and it does not replace strict execution.

The accepted foundation supplies the actual carry and output definitions, Canonical, Admissible, canonical_next_no_overflow, overflow_palindrome_iff, step_palindrome_iff_overflow, and canonical_admissible. All numeric conclusions use these exact definitions. The prior Blocks theorem remains unchanged.

## Relation to the actual196 bottleneck

This removes a logical ambiguity in the spatial language: under full physical admissibility, the grammar is an exact predecessor language for the overflowing-palindrome branch, rather than merely a list of necessary local fragments.

It does not establish avoidance of this language by the orbit starting at196. The exact remaining overflowing-branch question is whether any actual complete coefficient word at time k belongs to Blocks. The existing FirstHitReduction and nongrowth-frontier work remain necessary for the other branch.

The four-state return is in the column index. No ordinary-time regenerative return, complete ReturningRightCaps witness, or entry into the eight-bulk cap family is obtained. Such a temporal statement would still have to bind a genuine cap decomposition at actual orbit indices and prove its propagation and return. Spatial closure by itself does not supply those hypotheses.

No additional finite example, finite-width search, or counterexample family is used here. The result is a source-only universal converse with an explicit actual-orbit endpoint.

## Verification boundary

The draft contains16 theorem declarations, five private definitions, and two printed endpoints. The author audit records63 checks, including the seven exact local edge rows and unchanged dependency identities.

No Lean process, native interpreter, AST parser, kernel replay, project query, or workflow was invoked. The source is independently-review-pending and strict-pending. It remains outside the already-prepared three-source actual-orbit batch and every frozen cap continuation.
