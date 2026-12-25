# Actual lap-head response

Status: source reviewed; native compilation pending. The original P196 conjecture remains unresolved.

Let R be the SAME complete physical right-cap return of period304*k, k>0, with nonempty cap. For any lap index j, put x=head(R(304*j+8)) and use the actual omitted-tail carry b from that row and its original right exterior. The proposed theorem derives b<=1 and y=x%10+(x+b)/10 for the next head. Physical boundedness gives x<=18. Hence y<=10, with equality exactly when x=9 and b=1. A head x<=8 stays fixed across this edge.

The first three endpoints use periodic indexing by the original304*k. The fourth requires j<k and names the actual stored rows directly. The rebase proof retains the closing edge; it never assumes the cap itself has period304.

Four exact public theorem statements and import bindings are in CONTRACT.json and the independent STATIC_SOURCE_API_CHECKS.frontier_audit.json. This source reuses the pending EndBoundary result and the exact three-site LocalColumns02 repair. Both dependencies remain unaccepted in this packet. The older EndBoundary packet remains unchanged; its989f dependency is explicitly rebound to816b only for a future verified execution.

This restricts every phase8 boundary of a possible return. It does not by itself prove that a return exists or is impossible, nor that the decimal196 orbit enters this component. No accepted proof was repeated and no finite census was performed.
