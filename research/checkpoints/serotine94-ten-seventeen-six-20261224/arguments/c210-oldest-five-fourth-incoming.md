# Same-edge fourth refinement for the guarded oldest-five branches

Status: complete Lean source and full6/full9 audits; native NOT_RUN.

Let C_i = carry p i and H_i = carry p (L-i). The retained earlier incoming cover supplies all first-three correlations. The new caller requires L >= 4, emitted head5, and either emitted [5,12,10,14] or [5,17,0,9|14]. These are exactly the oldest alternatives already derived under the q3=4 guard; no occurrence is inferred.

For nongrowth the accepted fourth emission and carry transition give
y3 + 10(C4 + H3) = 2*p3 + C3 + H4,
C4 = floor((p3+C3)/10), H3 = floor((p3+H4)/10).
All carries are bounded by1 and p3<=18.

For [5,12,10], the retained cover gives C3=0,H3=1. Setting y3=14 forces p3=17,C4=1,H4=0. For [5,17,0], it gives C3=H3=1. Setting y3=9 forces p3=14,C4=1,H4=0; setting y3=14 forces p3=16,C4=1,H4=1. The Lean proof handles the three small implications separately and constructs the exact disjunction explicitly.

The growing cover only emits [5,12,10]. It gives p2=3+9*H2 with H2,H3 binary. Thus the actual delayed residue (p2+H3)%10 is at most4: p2 is3 or12, with no bit silently selected. The actual fourth emission is (p3+C3)%10 plus this residue, hence at most13. It cannot equal14. Therefore all three selected target alternatives force nongrowth on the SAME supplied incoming edge.

The result retains the complete prior cover, then adds top carry0, exact unchanged width, low fourth carry1, and all three correlated fourth alternatives. The physical wrapper transfers the target's indices0,1,2,3 along the same map and retains every caller premise. This is a necessary restriction, not an actual196 occurrence claim or a global nonpalindrome theorem.
