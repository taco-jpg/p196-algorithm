# Complete uniform phase51–53 maps

Status: source only; independent peer and first native gate are pending. Sole direct import is the accepted f83c32d6 FiftyHeadExclusion module, bound to the recovered exact601 core.

The phase51 input/output collars are16/14. Its complete boundary gives exitCarry(Q51,0)=1 and Q52=aligned(Q51,0,1); the established reverse1 outlet0 guard is reused. Neither short input nor short output is silently removed.

The phase52 collars14/10 give phase52Prefix(Q52)=Q53++[10], with actual low inlet1, high pad2 plus the actual reverse1 outlet, and full terminal10.

The phase53 physical frame consumes18. Its collars10/2 give aligned(Q53,0,1)++[1+exitCarry(Q53,0)]=18::Q54. Its actual reverse1 outlet0 then forces Q53=9::S, bounded S, S nonempty, reverse1 outlet0, and Q54=aligned(S,0,1)++[1+exitCarry(S,0)]. The terminal remains variable1/2.

The same whole equations force Q52.head6 or15. Combining the true phase51 reverse1 outlet with its aligned word leaves exactly the necessary triples (Q51.head, Q51.tail.reverse1 outlet, Q52.head)=(3,0,6) or(7,1,15). These are necessary rows, with no realization assertion.

The physical endpoint preserves the complete prior Head12CompleteTrace and FiftyHeadTrace, all three actual acceptance equations, bounded words, full boundaries, and the actual Q53 suffix. It does not assume K3 or another late branch. A separate application may intersect these rows with the already established K3 source; no such application is claimed by this module.

Proof structure: three raw complete-frame lemmas, a minimal scalar inversion, two actual-word head transports, and one physical wrapper. Empty A at phase53 contradicts the true inlet1 outlet0; empty S contradicts that same outlet after the forced nine. Empty Q52 gives the actual singleton prefix[8], incompatible with the required leading9. The phase51 target boundary is canceled only after its terminal14 is identified.
