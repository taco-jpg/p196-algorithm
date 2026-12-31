# Same-witness high fourth-column restriction for actual [6,8,7]

Status: source-only, native compilation pending for this module and four suppliers. This is not a proof of P196.

The prior selected-history theorem supplies one actual growing predecessor with prefix [15,2+9a,5+9b], actual lower carry bits a,b, and the complete OverflowTail for the current [6,8,7,v]. It already excludes a=b=0 using the pending actual [15,2,5] obstruction.

If a=0, then b=1 and that same predecessor has prefix [15,2,14]. The pending [15,2,14] fourth-column theorem bounds its next coefficient D by17. The first two scalar equations of the preserved tail force reverse bits0,1. The last equation is v=(D+1)%10+(14+c)%10, with c=(D+r)/10 for an actual bit r. For D≤17, splitting c=0 or1 gives v≤13. Both neutral D=9 cases are retained. Hence current v≥14 forces a=1.

The public theorem takes only canonical actual196 membership and prefix [6,8,7]. Its conclusion retains every field of the prior whole-history predicate, adding the conditional v≥14→a=1 inside the same existential witness. No new public clock, width, or carry assumption is introduced.

The JavaScript reviewer ran19 checks with no failures, including all36 bounded last-cell possibilities. This is structural and finite arithmetic evidence only; Lean compilation, independent replay, import, and full statement audit remain NOT_RUN.
