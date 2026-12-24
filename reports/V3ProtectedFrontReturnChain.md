# Variable-time original-family return chains

## Verification status 和 dependency

The source `lean/P196/V3ProtectedFront/ReturnChain.lean`, blob `19e7661da14afe390c8ca2baaff2ded06ee7a344`, passed compilation, fresh official replay 和 both endpoint audits at sourcea104fe9, run51537812490/job159282054527. The sole import is the unchanged verified ReturnTiming. Exact complete receipt: reports/verification/V3ProtectedFront_a104fe9_full.zip.

The existing Trace and Horizon endpoints were checked first. They concern finite single-step certified-front paths and actual reach/contact from one source. This module instead consumes the existing ordinary return theorem at a sequence of different original-family sources. It introduces no new physical transition, certificate table, or abstract front-path proof.

## Actual chain and explicit edge guards

For arbitrary sequences of natural numbers \(q_i,a_i,k_i,T_i\) and suffix choices \(c_i\in\mathrm{Fin}\,2\), define
\[
N_i=\texttt{SourceCapture.originalValue}(q_i,a_i+1,k_i,c_i).
\]
The actual outer reserve is \(o_i=a_i+1\). For every edge \(i<n\), the theorem requires all three conditions:
\[
0<T_i,\qquad T_i<88(a_i+1)+79,\qquad
\operatorname{orbit}_{10}(N_i,T_i)=N_{i+1}.
\]
The middle condition is each source's own strict precontact bound. The last equation uses actual ordinary integer orbits; the target of one edge is the same source used by the next edge. Neutral and inner reserves, duration, and either of the two original suffix choices may change at every edge.

Define \(E_0=0\) and \(E_{i+1}=E_i+T_i\), matching the Lean definition `elapsed`.

## Finite conserved budget and count

`finite_original_return_chain` proves
\[
E_n+88a_n=88a_0,\qquad n\le a_0.
\]
Equivalently, with actual outer reserves,
\[
E_n+88o_n=88o_0,\qquad n\le o_0-1.
\]

For each edge, the unchanged verified `original_return_time_before_contact` supplies
\(T_i+88a_{i+1}=88a_i\). Positivity forces \(a_{i+1}<a_i\). The finite proof only accumulates these actual-edge consequences; its internal induction retains the stronger count \(i+a_i\le a_0\).

## No infinite protected renewal chain

`no_infinite_original_return_chain` retains positivity and the explicit precontact bound for every index and excludes the universal actual-return equality. Applying the finite endpoint at \(n=a_0+1\) contradicts its count bound.

The conclusion allows variable durations and changing stocks/suffix choices. It excludes no chain containing a segment at or after that segment's source contact. It asserts no global impossibility for other families, arbitrary W20 caps, ancestry from the number 196, or all-time palindrome avoidance.

## Registry endpoints

1. `V3ProtectedFront.ReturnChain.finite_original_return_chain`
2. `V3ProtectedFront.ReturnChain.no_infinite_original_return_chain`

No previously verified source needs modification.
