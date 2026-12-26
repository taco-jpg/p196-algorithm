# Agent16 parametric first-column proof: exact Lean coverage

Source: [Agent16F2ParametricRootFamily.md](../../nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md), the complete mathematical theorem and its multiplicity/rotation argument.

## Quantifiers and source semantics

The public theorem `P196.PaperParametricRoot.parametric_root_exists_iff` quantifies every natural base `b>=2`, every run parameter `r>=1`, and every natural temporal phase. The schedule is the literal Boolean list `1 0^r 11 0^(r+1)`, of length `2r+4`. `rotatedSchedule_native` proves that the phase convention is the standard `List.rotateLeft` convention.

The existence predicate is the original `PaperRootRun.CanonicalRootColumn`, with the physical first coefficient positive. Its local relation is the existing `MultiCounterJunction.TStep`. The frozen `PaperRepeated101100.CarryStep` strengthens this relation by retaining the outgoing high carry; its `Run` retains the entire carry word and determines every coefficient. The new proof reuses these relations and the existing source bridges without replacing their arithmetic.

## Complete theorem chain

| Source argument | Proved endpoint or bridge | Exact content |
| --- | --- | --- |
| Zero-block binary expansion | `zero_step_iff`, `zero_run_affine`, `zero_run_of_affine` | An actual zero run gives `y=2^q*x+U`. Conversely, this equality with the final pair-coefficient bound constructs every local legal carry step. Intermediate carry inequalities are proved, not assumed. |
| Unique binary block | `binary_injective`, `bits_value` | Every `U<2^q` has exactly one length-`q` Boolean encoding. |
| Forced middle and initial high coefficient | `root_decomposition` | Actual consecutive overflow steps followed by a zero force `b-1,b,1`; the leading overflow followed by a zero forces the initial coefficient at least `b`. Both full zero-block carry words are retained. |
| Three arithmetic cases | `parameters_cases`, `computed_parameters`, `root_history_iff` | From the actual blocks, the first post-overflow coefficient is `1`, `2` or `3`. The resulting exact cases are `U=a-1,V=0,b=2a`; `U=u,V=u+2,b=2a+u+1`; and `U=u,V=u+a+3,b=3a+u+1,u+4<=a`. Every case is constructed in the actual relation. |
| Exact base interval | `allowed_powers`, `parametric_root_exists_iff` | For `r=1`, exactly bases `4..6`; for `r>=2`, exactly `2^(r+1)<=b` and `b+3<=2^(r+2)`. The latter avoids truncated natural subtraction and is equivalent to the paper's upper bound. |
| Exactly four carry histories | `carryWord_injective`, `exact_history_count` | Only the carries at positions `0` and `r+2` are free. The list contains all four choices exactly once and contains every actual closed history. |
| All rotations | `exact_rotated_history_count`, `parametric_root_count` | Rotation uses the existing exact inverse on the initial coefficient and whole carry word. It preserves positivity and multiplicity; no rotational quotient is taken. |
| Original-source correspondence | `canonical_column_counted`, `carry_path_counted`, `counted_canonical_column` | Every original positive source column is counted with its entire coefficient sequence; every prescribed actual carry word is preserved; every counted history supplies the original source relation and its specified carries. |

## Counting convention and limits

A history consists of its initial pair coefficient and its `2r+4` high-carry bits. All later coefficients follow from the exact deterministic transition. Arbitrary values of a function outside the finite temporal interval, unused partner digits at nonoverflow times, and derived mismatch flags are not additional choices. The four histories are counted separately at each chosen temporal phase.

The result does not claim a reachable spatial cycle, an SCC census, a second-column extension, a periodic center, an ordinary integer orbit, or a Lychrel result. The `r=1` overlap with PaperRepeated101100 is reused at the semantic level; this new package proves the previously uncovered arbitrary-`r` classification. The independent finite controls in the source are not used as proof hypotheses.

## Verification

All six modules compile with Lean4.19.0 and Std. Every registered endpoint is listed in `Main.lean` for axiom inspection. Independent module replay uses `lean4checker`; only the standard permitted axioms are accepted. There are no admitted proofs, native evaluation proofs, custom axioms, or finite parameter caps.
