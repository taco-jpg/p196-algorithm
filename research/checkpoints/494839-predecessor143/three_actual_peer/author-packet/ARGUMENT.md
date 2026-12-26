# Clock-zero three-row boundary compatibility

Status: SOURCE COMPLETE; NOT_INVOKED. No native acceptance is claimed.

## Exact scope

For two actual edges Q -> R -> S with clock(t)=0 and clock(u)=1, depth 0<k<=width, and R[k-1]=9, the simultaneous equalities H_Q(k)=L_R(k)=H_R(k)=H_S(k-advance(u))=c and L_Q(k)!=c are impossible. The final normalization time v is arbitrary in the edge lemma and is bound to t+2 in the actual cap wrapper. No low-carry hypothesis on S occurs.

## Proof structure

At k=width, the retained physical endpoint API gives L_Q(k)=H_Q(k)=scalarCarry(t), contradicting L_Q(k)!=c. In the interior, the retained original-cell API binds the actual coefficient q=Q[k], its low bit and next high bit. The same edge determines r=R[k]. The second edge's original moving/stationary cell formula is exposed through a two-choice, environment-checked accessor; no original proof body is copied or recompiled. It binds S[k-advance(u)] to r and the actual previous coefficient R[k-1]=9. Tail's original carry bounds apply to the actual next high bits of R and S. The root-authored finite Nat wrappers then contradict c=0 or c=1 respectively.

The caps wrapper binds the two edges at t and t+1, retains t+2<240 explicitly and proves the second clock is one. The Boolean predicate uses only the two retained source/middle prefixes and three actual inward carries. The offset theorem normalizes clock and physical left-port expressions at b=0,80,160. It does not identify actual rows or replace unknown carries.

## Nonduplication

The retained MovingNineTail and StationaryNineTail public exclusions require unequal source low/high bits at a nine boundary. Here the middle row R has equal low/high bits, so those public exclusions do not directly apply. Their exact private cell formulas are reused without reproof. Arithmetic support af730 is a separate root-authored component; this packet does not rerun its finite checks.

## Qualification

Both new sources are NOT_INVOKED. Compilation, axiom output, binary production, original-object installation and native acceptance remain pending. One JavaScript authoring attempt failed before any source write because a Lean backtick appeared inside a JavaScript template literal. The authoring string construction was repaired before the final source was saved. This was not a Lean invocation and produced no failed Lean source or object.
