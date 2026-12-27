# Phase-six five-cell exclusion

Status: source only, uncompiled. P196 remains undecided.

The new module targets an actual local obstruction on the SAME positive 304*k return. With J=8+r and r+4<(R0).length, the actual phase-six cells J through J+4 cannot be [11,16,11,16,11]. This proposed statement requires no supplied phase-eight all-18 interval. The parameter-two lift corollary adds its profile explicitly.

For phase five, write B_i for the coefficient and P_i,Q_i for its actual forward/reverse scans. The odd update is y_i=(B_i+P_i)%10+(B_i+Q_(i+1))%10. Both quotient recurrences remain attached. An output11 forces equal exits, P_i+Q_(i+1)=1, and B_i=5+10*P_(i+1). An output16 forces equal exits, P_i=Q_(i+1), and B_i+P_i=8+10*P_(i+1). The five outputs therefore have four predecessor words:

- [5,18,5,8,5]
- [15,17,15,7,15]
- [5,8,5,18,5]
- [15,7,15,17,15]

The computation finds no bounded even-edge predecessor for any of these words. The Lean source encodes one phase-four coefficient a and its actual scan bits l,h as4*a+2*l+h in range76. An edge to code(b,m,n) requires m=(a+l)/10, h=(a+n)/10 and output=(b+m)%10+(a+n)%10. Its finite transition certificate uses ordinary decide inside Lean. A membership argument embeds an actual six-cell predecessor into the reachable sets, whose final sets are specified to reduce to empty.

The indexing is essential: phase-four source positions start at J-1; phase-five and phase-six positions start at J. The actual adapter retains both original Accept edges, original full-row scans, coefficient bounds and the literal zero target-left crops at phases4 and5. It reuses accepted LocalColumns, PrefixReturn and Rotation helpers through exact private-name bridges already used in the accepted OddEighteen module. The original100 dependency closure suffices. No pending profile or temporal module is imported.

The last corollary states that an explicitly supplied normalized d=2 phase-six profile cannot start with five actual lift bits1. Strict compilation, same-object kernel replay and exact endpoint axiom audits are still required. No occurrence, First228 witness or global return exclusion is claimed.
