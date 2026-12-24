# Independent source review: odd-cut fourth-stream periodization

Status: source-level semantic review only. No Lean source was implemented or compiled, no native graph query ran, 和 no accepted theorem was reproved. Researcher58 owns the wrapper; researcher4 retains the odd-block finite checker.

## Exact sources inspected

- Original `CoherentFourthUpTo`: Git blob `b9abe359ba309fc304c115670fda89229bc6e5f0`, namespace `UniformSixRelaxationProbe.CoherentFourthStream`; reviewed complete source, including its physical consumers.
- `StationaryFourthProjection.lean.txt` 和 `StationaryFourthStream.lean.txt`: commit `d32a08afe08c6194efec922c26955c2fe84fcd9c`, prefix `research/checkpoints/serotine4-stationary-fourth-projection/`.
- `StationaryFourthFibre.lean.txt` 和 `StationaryFourthFinite.lean.txt`: commit `a2186d4110c68cd5222f8ad2ce29e09d1a3ba535`, same prefix plus `recovery_20261224/`.
- Existing paper argument: issue481/comment8039282027. Explicit ownership split: issue481/comment8043049490. Researcher58 claim: issue481/comment8043267714.
- Existing finite pigeonhole API: `Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le` in `lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean`; inspect/reuse the accepted import tuple rather than proving a replacement.

The original standalone FourthTail blob is known only by abbreviated `d22af095` in the inspected correspondence. Its full blob was not recovered here. The inspected Projection source exposes the exact definitional FourTailStep shape through its `change` statement. No independent claim about a different FourthTail version is made.

## Proposed mathematical contract

Let D=(u,w,z,x,b) be five observations on natural absolute times. Require every component to satisfy f(t+12)=f(t) for every natural t. Require an explicit odd absolute start s, `s % 2 = 1`, 和 a horizon T with `s+228 <= T`.

From the unchanged `CoherentFourthUpTo T u w z x b`, extract the SAME original v,k streams. A correct finite conclusion is a d with `1 <= d <= 19`, an odd start a with `a=s+12*i` for some `i<20`, 和 a complete coherent segment of P=12*d edges from a to a+P, whose entire endpoint pair agrees: `(v a,k a)=(v (a+P),k (a+P))`. The start may be transported back to s using the observation periodicity; the parity clock must remain absolute.

The stronger periodization endpoint may repeat that closed segment to obtain a new abstract coherent stream from the same odd observed phase. The new stream need not equal the original physical stream outside the selected segment. The period bound need not be primitive or unique.

## Required sampling facts

For each i in Fin20, sample `r_i=s+12*i.val`. All samples satisfy `r_i <= s+228 <= T`. The original bound at those times supplies v<=18, k<=1, 和 `b(r_i)=(v(r_i)+k(r_i))/10`.

The explicit periodicity of b gives `b(r_i)=b(s)`. This shared quotient is essential: without it there are 38 bounded pairs, not one 19-element fibre. The quotient is binary by the original bounds.

Use the existing fibre decoder/inverse to map the 20 sampled PAIRS into Fin19. The published `indexOf` is `2*v+k-19*b`; `fibre_indexOf` recovers the whole original pair. The accepted `fin_injective_le 20 19` contradicts injectivity, producing distinct samples. Order the two indices i<j, set d=j-i, a=s+12*i, 和 P=12*d. Then `a+P=s+12*j <= T`, P>0, P<=228, P is even, 和 a is odd.

Do not replace pair equality by coefficient equality in the stated extraction. The single shared state contains the inward carry as well as the coefficient. Do not silently assign unrelated carry witnesses after selecting the repetition.

## Exact edge interface

The original edge at r<T is an existential pair n,j with n<=18, j<=1, `k r=(n+j)/10`, 和 the original

```lean
FourTailStep (decide (r%2=0)) false
  (u r) n (v r) (w r) (z r) (x r) j
  (v (r+1)) (w (r+1)) (z (r+1)) (x (r+1))
```

The SAME source n,j witnesses the inlet quotient 和 the FourthTail update. This witness is edge-local. The target inlet k(r+1) is retained in the global bounded port stream; the original FourTailStep conclusion contains only the target coefficient v(r+1) together with the three visible targets.

The already written projected iff preserves this exact edge. Its converse recovers only edge-local fifth witnesses. No temporal transition equation for n or j follows.

## Last-edge modulo audit

Define the local repeated port at relative time t as `pInf(t)=p(t % P)`, where p(r)=(v(a+r),k(a+r)) on the closed segment 0..P. Require p(P)=p(0).

For r=t%P, the original edge begins at a+r. Since r<P, this lies below a+P<=T. If r+1<P, the next repeated port is p(r+1). If r=P-1, the next repeated port is p(0)=p(P), exactly the original terminal port. Reuse the original edge witness at a+r, including its source n,j.

Visible observations at the new time 和 original selected time agree because their difference is a multiple of 12; the same is true for the target observations at the next time. The parity tests agree because P 和 a-s are even. Equality of only current visible rows is insufficient: the target w,z,x terms at r+1 must also be transported.

## Last-guard modulo audit

The original guard begins at an odd absolute time 和 uses three coefficients at r,r+1,r+2. At odd-start a 和 even period P, an active guard in the repeated local stream has an EVEN remainder r. Consequently `r <= P-2`; the problematic r=P-1 branch is impossible.

- If r<P-2, both later indices are internal to the selected segment. The original complete three-row guard transfers directly.
- If r=P-2, the final two indices are P-1 和 P. The second successor wraps to p(0), replaced by p(P) using the endpoint equality. The original guard at a+P-2 is present because its last index is a+P<=T.
- There is no active guard starting at the final relative index P-1, whose absolute time is even. Thus no guard needs an unrecorded original row at a+P+1.

This is the exact reason one port suffices at an odd cut. At an even cut, a guard may begin at the final index 和 need a future row beyond the selected endpoint; mere endpoint-pair equality would not discharge that obligation. Preserve the odd-start premise in every wrapper.

## Avoid an origin-reset error

`CoherentFourthUpTo` computes its phase from the argument t itself. Merely shifting all observations by an odd a 和 renaming the new first index zero flips the H flag. Therefore the naive claim `CoherentFourthUpTo N (fun t => u(a+t)) ...` is not the intended odd-start statement.

Use the existing `Segment D first T p` with its explicit `first+i` parity, or an equivalent absolute-start interface from researcher4. A global-origin-zero conclusion is possible only with an explicitly phase-aligned backward cyclic rotation; that is a separate reindexing proof. The simplest reviewable conclusion retains the odd absolute start.

## Physical scope 和 horizon boundary

The original predicate starts at zero. An odd-start segment of 228 edges beginning at s=1 ends at 229. Therefore `CoherentFourthUpTo 228` alone does not supply the required segment; the minimum such original horizon is229. The segment itself contains229 port rows, while the source horizon0..229 contains230 rows.

The original `fields_coherent_fourth_up_to` requires `Fields.Laws E M (T+1)`, `K+5<M`, `origin t+3<=K` for every t<=T, 和 both uniform physical columns K+3,K+4 through T. Its extra source row supplies terminal coefficient/inlet bounds. The First228 consumer retains all these finite margins. None may be inferred merely from the name First228, the observed12-cycle, or the extracted abstract return.

The periodized lift is an abstract fourth-column relaxation. It supplies no physical full-width cap, actual196 invariant, all-time fixed physical coordinate, coherent fifth-column dynamics, or P196 verdict. The useful consequence is a sound bounded-period target for ruling out every abstract compatible lift of this fixed observed periodic trace; failing period12 alone remains insufficient.

## Review outcome

The paper implication is semantically sound under the explicit odd-start, complete-horizon, five-observation periodicity, SAME-pair closure, 和 unchanged edge/guard premises above. The most material implementation risks are: resetting odd phase to zero; using T=228 with s=1; omitting terminal bounds; forgetting target observations on the closing edge; omitting the guard at relative P-2; or claiming physical realization from edge-local fifth witnesses.

No Lean acceptance is asserted by this note. Exact new compiler/replay/imported-audit results remain the implementing researcher's responsibility.
