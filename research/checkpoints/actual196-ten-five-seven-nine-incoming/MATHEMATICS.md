# Exact low-arm incoming classifier

Status: SOURCE_ONLY_UNCOMPILED. No native or independent acceptance is claimed.

For the SAME actual canonical row [10,5,7,9] at (k,W), W>=9, the immediate predecessor is growing. The source first retains the nongrowing alternative, carries it through [5,2,13,14] -> [2,11,6,7] -> [1,5,13,3] at successively smaller actual clocks, and applies the existing Task40 fourth>=8 API to that exact final canonical row. Both intermediate nongrowing width equations identify the SAME width; every profile stores low/reflected carry lists. No unrelated occurrence is substituted.

The growing alternative yields a canonical predecessor p at (k-1,L), L+1=W, L>=8, L<W, with columns [9,15,1+9*a,8+9*b]. The low carries are [0,0,1,a,b]; reflected carries are [1,1,a,b,t], with a,b,t<=1. The identities a=carry(L-2), b=carry(L-3), t=carry(L-4), the full all-column join and L=8 => t=b are explicit.

The three new nongrowing scalar specializations retain quotient-boundary cases. The three new growing scalar specializations split only free binary parameters, not let-defined carries. The fixed numeric carry2 proof stops after rw closes its goal; no trailing tactic is present.

Sixteen helper declarations are literal from the accepted Task42 source. One generic NgCell specialization is literal from Task38; one exact cell is literal from current Task14. These donor bodies are copied, not imported as whole modules or counted as new proof work. The exact Task40 lower-bound endpoint is imported directly and is not reproved. Its unresolved compatibility sites and unheld whole-module genuine remain explicit barriers to native readiness.

This continues only the oldest a4=0 branch of the saved six-predecessor outer history. The a4=1 row [10,14,7,9], outer u=0 arm, and Task21 compatibility debt remain unchanged. The surviving [9,15,1+9*a,8+9*b] family still needs an actual-history obstruction or strict return; no finite-family closure is asserted.
