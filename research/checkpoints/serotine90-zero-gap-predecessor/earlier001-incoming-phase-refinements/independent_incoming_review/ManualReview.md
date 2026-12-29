# Independent review of the earlier001 incoming phases

Status: **SOURCE REVIEW PASS; NATIVE VERIFICATION PENDING**.

Selected pairs are unchanged:

- Core source1ff89a8fef4af2b4adfaa8b27440e35e77add43f; audit19bf42b353bee89e102e4f70c0b1b47795690abe.
- Actual196 attachment source276ce4b9d494a63aab5ea48e27321b4740b9f4e0; audita33e63638038d1b8305666fc2f826fcd053ba4cb.

The seven complete public interfaces have arities9,3,5,7,11,13,16. Their imported audits preserve the full hypotheses and conclusions. This review does not claim native execution or elimination of any whole earlier001 branch.

## Physical third-column bound

For an admissible row q of width N≥3, assume terminal carry1, output head k∈{1,2}, and second output k+2. The outer equation and reflected carry recurrence force q0=k+9 and low carry1.

The accepted physical_matched_growing_offset theorem is called once, with the complete fourteen arguments. Its scalar values are index1, base k, offset2, and phase1. The previous input coefficient, ordinary carry, and reflected previous carry all match those required by the supplier. The positive offset restriction is2∈[1,8]. Its conclusion is

\[
q_1=2+9b_1,\qquad c_2=b_1,
\]

where \(c_i=\operatorname{carry}(q,i)\) and \(b_i=\operatorname{carry}(q,N-i)\).

The actual growing third equation is

\[
p_2+10b_1=d_2+q_1+b_2,
\]

where d2 is an ordinary output digit. Substitution gives p2=d2+2+b2-b1≤12 because d2≤9 and both b1,b2 are binary. The source keeps all four terms and uses the exact supplier conclusion; it does not infer this bound from an enumerated inverse list.

## No output prefix [1,3,13]

The actual output prefix first supplies the necessary input width through input_width_ge_four. If the terminal carry is0, the existing outer lower bound contradicts first output1. If it is1, the preceding physical bound with k=1 gives third output≤12, contradicting13.

This is a physical one-step obstruction for any admissible finite row. Its later numeric corollary applies to a positive seed at every time t≥1 by taking a canonical representation of the actual predecessor, applying representation_next, and using canonical uniqueness to identify the supplied current row.

## Nongrowing [2,7,7] inverse

Assume no terminal carry. The accepted even inverse at index0 fixes q0=1 and ordinary/reflected first carries0.

At index1, the reflected incoming carry is0. The exact equation is

\[
7+10c_2=2q_1+b_2,\qquad
0=\lfloor(q_1+b_2)/10\rfloor,\qquad c_2=\lfloor q_1/10\rfloor.
\]

The binary bounds give q1=3, c2=0, b2=1.

The reflected incoming carry at index2 is therefore1. The complete next balance is

\[
7+10(c_3+1)=2q_2+b_3,\qquad
1=\lfloor(q_2+b_3)/10\rfloor,\qquad c_3=\lfloor q_2/10\rfloor.
\]

With q2≤18 and binary carries, q2=13, c3=1, b3=1. The ordinary next carry c3 is essential in this equation. The result is the predecessor prefix[1,3,13].

## Exact ages for the two incoming phases

For a positive seed and supplied canonical rows at times t-1 and t, the core first derives the entire physical one-step map and exact width from representation_next and canonical uniqueness.

For current prefix[2,7,7], the theorem requires t≥2. Its predecessor then has age t-1≥1. If the incoming step were nongrowing, the inverse above would make that actual predecessor start[1,3,13], contradicting the positive-age obstruction. The theorem concludes growth1, current width N+1, exact nextWidth, and equality of every active coefficient. The source does not apply this age argument at t=1.

For current prefix[2,4,z] with z∈{14,17}, t≥1 suffices. A growing incoming step would satisfy the physical bound with k=2 and hence z≤12. This contradicts both allowed tails. The theorem concludes nongrowth0, equal widths, exact nextWidth, and the entire active map.

The positive seed hypothesis remains explicit in both complete interfaces. Its unused status in the second proof does not weaken or alter that public interface.

## Literal196 attachment and preservation of existing results

The attachment assumes T≥8, a supplied canonical p at T-6, and a supplied canonical g at T-3. The U→V→R→G carry sequence is exactly001. It assumes supplied G prefix[10,9,9] and U head2.

The result has three parts:

1. The entire old actual196001_second_profiles result, including W=L+1, every active coefficient of the three-step map to the same supplied g, all widths, outer carries, and SecondProfiles.
2. The entire physical001_nine_nine_third_profiles result. Only its bound local name g is renamed gRaw. All ThirdEquations, correlated branches, third carries, and the four complete U alternatives survive.
3. One canonical predecessor a at time T-7, with its width N and the complete map to the same p at T-6. Both new phase implications use this same a and N.

The T≥8 clock yields t=T-6≥2, (T-6)-1=T-7, and T-7+1=T-6. The raw G equations at indices0,1,2 are derived from the full old map and W=L+1. They are not added as extra raw premises.

The one predecessor a is obtained before either conditional branch. It is reused in both calls to the core phase theorems. No branch chooses a separate predecessor, substitutes a different U, or replaces the supplied G representation.

## All four alternatives remain

The full result retains U prefixes[2,4,9], [2,4,14], [2,4,17], and[2,7,7]. Its new information is conditional:

- U[2,7,7] has a growing incoming step.
- U[2,4,14] or U[2,4,17] has a nongrowing incoming step.
- U[2,4,9] has no new incoming-phase restriction.

The attachment does not eliminate an entire U branch. It gives additional exact ancestry constraints that may be combined with later compatible reductions.

## Verification evidence and remaining gate

The independent comparator passed12/12 groups on its first invocation. It parses complete terminal theorem delimiters rather than stopping at internal let assignments. It compares all seven full source/audit types and argument orders, verifies complete parent-result retention, the unique full14 supplier call, all clock and same-row maps, and the unchanged four-branch scope. This is source-level evidence.

The original author evidence is preserved separately:16/18 original groups passed, followed by3/3 focused checks repairing two observer-only duplicated separators. Neither author comparator was replayed. No selected Lean source or audit changed.

Whole Foundation, Prefix, matched-offset, old actual, and raw-third source bodies were inspected for the relevant public APIs. Historical native acceptance of suppliers remains as recorded by Root; this reviewer did not replay them. In particular, the raw001 third module remains subject to its owner's native diagnostic after the reported SIGKILL. No compiled result is inferred from the successful source review.

All seven public proofs are solver-free. Private arithmetic helpers use explicit bounds; the largest new scalar helper has four Nat variables. No mathematical defect or likely API mismatch was found. Actual Lean compilation, imported audits, dependency acceptance, and axiom reports remain required before the new claims are classified as Lean-verified.
