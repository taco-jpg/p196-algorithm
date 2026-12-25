# Same phase10 predecessor of the phase13 six/fourteen branch

Source complete; independent review and first Lean compilation, same-object official replay, and endpoint audits remain pending. Outside frozen Completion28.

For z in {5,14}, bounded R and phase10Prefix(R,z) beginning [11,14] imply R begins [5,9], [5,18], or [14,18]. In the first case the SAME remaining suffix has reverse exit0 at the actual inlet (z+1)/10. Empty and singleton R are handled explicitly.

The physical consumer uses the accepted actual phase10 producer and the pending earlier pullback from sourceb84300f1. It retains S=11::14::T, Q11=S++[10], Q12=aligned(S,1,1)++[2], exitCarry(T.reverse,1)=0, and exitCarry(aligned(T,1,1).reverse,0)=1. These are necessary conditions; P196 remains unresolved.
