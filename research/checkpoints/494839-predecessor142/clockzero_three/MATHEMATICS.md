# New clock-zero three-row obstruction

Status: complete computational graph and Lean source, NOT_INVOKED. P196, ordinary196, whole W20 and originalN12 remain unresolved.

In fields(Qlow,Qhigh,Rlow,Rhigh,Slow,Shigh,previous_R_high_digit), the new forbidden states are (0,1,1,1,a,1,0) and (1,0,0,0,a,0,9), a=0 or1. Each has zero outgoing cells. They are disjoint from the16 known clock-one obstructions. The640-state,12160-cell graph has620 reachable states in each of six scalar contexts. Exact-length predecessor sets stabilize at4 cells for stationary middle edges,3 for moving. These reachability counts remain computational evidence.

Let q<=18 and Hn,hn,bn be next high-carry bits. For Qlow1/Qhigh0, R=(q+1)%10+(q+Hn)%10 is at least1, but Rhigh0/delay9/Shigh0 require R=0. For Qlow0/Qhigh1, R=q%10+(q+Hn)%10 is at most17, but Rlow1/Rhigh1/delay0/Shigh1 require R=18. ClockZeroThreeRowCellFinite formalizes these two local contradictions in152 cases each and two natural-number wrappers;4 axiom prints remain pending.

Frontier owns actual-cap binding to the SAME consecutive Q,R,S, k>0<=width and targetdepth k-advance(t+1). At k=width existing physical endpoints contradict Qlow!=Qhigh. Otherwise the first unknown cell supplies the contradiction. No saved-DAG reduction has yet been computed.

The two-row relaxation is saturated: every16 boundary state reaches every4 scalar endpoints in exactly2 cells, and endpoint loops extend to any length>=2. Its complete64 witnesses and Lean source are retained. Current source d021fc42557be83baa30e86a0f374733c6bd4215 corrects the two full Boolean conjunctions in path_append. Peer pending;3 prints pending; this relation-level result proves no actual-cap existence.

The first three-row JS program failed at parsing before function execution. Corrected encoding10*(32*Qlow+16*Qhigh+8*Rlow+4*Rhigh+2*Slow+Shigh)+d executed once in32ms. Full old/new programs, failure correction, graph and receipt are saved. No prior transition model or original acquisition was rerun.
