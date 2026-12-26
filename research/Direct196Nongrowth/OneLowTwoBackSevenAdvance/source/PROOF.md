# SAME selected strict-U7 successor

Status: complete constructive Lean source and expanded full4 audit; compilation, same-object replay, and native audit are pending. No new actual196 result or recurrence is claimed.

The direct import is the complete ThreeFourNine R1 parent. This module returns that whole parent before adding one consequence under its existing strict U7 guard. The 32 original public arguments, original selected Q exit, and previous witness/history remain unchanged.

## Exact local point

At the following index the actual low carries are 011 and reflected carries are 010. Writing the actual U/T/R values as x,y,z and the actual inward reflected carries as eta,theta,phi, the emission equations are

    y = x % 10 + (x + eta) % 10
    z = (y + 1) % 10 + (y + theta) % 10
    q = (z + 1) % 10 + (z + phi) % 10.

The reflected equations are 0=(x+eta)/10, 1=(y+theta)/10, and 0=(z+phi)/10. Every inward carry is bounded by1. The actual Q cover is 9/10/11/14; no carry bit is freely chosen.

The first equation and U-back0 give y=2*x+eta and 9<=y<=18. If y=9, T-back1 forces theta=1 and z=0, giving q<=2, contrary to the cover. Otherwise y>=10 and z+20=2*y+1+theta. The z=9 case gives the second row below. In the remaining z<=8 case, q=2*z+1+phi; the four supplied Q values determine the other four rows deductively.

| U | T | R | Q | inward U,T,R | outgoing low U,T,R | following E |
|---|---|---|---|---|---|---|
| 5 | 11 | 4 | 9 | 1,1,0 | 0,1,0 | 1 or10 |
| 7 | 14 | 9 | 9 | 0,0,0 | 0,1,1 | 3 or12 |
| 5 | 11 | 4 | 10 | 1,1,1 | 0,1,0 | 1 or10 |
| 6 | 12 | 5 | 11 | 0,0,0 | 0,1,0 | 2 or11 |
| 6 | 12 | 6 | 14 | 0,1,1 | 0,1,0 | 2 or11 |

This proof uses no assignment search, interval census, or large simp_all tree. The data checker verifies only these five supplied rows and the written derivation identities.

## SAME E transport and room

The current strict U7 at j=i+2 has the exact ThreeAdvance row U7/T14/R9/Q9 and E_j=4+9*E-back_j with matching E-low at j+1. Its actual outgoing cuts supply the next point at k=j+1.

Initially j<E gives k<=E and k<L=E+1, sufficient to apply the local point. Every resulting row has U_k>=5. If k=E, admissibility reflects U_k to the already retained u0=1, a contradiction. Thus k<E is derived internally; no stronger selected bound is assumed.

The literal matched_e_step helper is reused at base4 with offset U_k-4 in1..3. It yields

    E_k = (U_k-4) + 9*E-back_k,
    E-low_(k+1) = E-back_k.

All five E families above retain the actual same-row carry correlations. Both aliases of every family are preserved.

## Strict U5 is excluded; selected U5 remains

When k<selected, the original prefix gives Q_k=9. The five-row result leaves U_k5 or7. The U5 row has T11/R4, inward110 and outgoing low010. At ell=k+1 its actual low carries are010 and reflected U/T carries are11. The original selected certificate supplies ell<=selected<L and the complete Q cover at ell, including equality ell=selected.

The actual U-low0/back1 room lemma gives ell+1<L, hence ell<E. SAME E_k1/10 and the growing E equation give U_ell<=11. The second public point reuses the prior upper11 proof head: U-back1 forces U>=9; U10/11 would force T<=3, contrary to T-back1. Thus U=T=9 with both inward carries1. T-low1 then forces R=0, and R-low0 gives Q<=1. This contradicts the SAME Q cover at ell.

The argument uses k<selected and does not remove the selected-equality U5/Q10 row. All three equality rows remain exactly stated in SevenExitRows. At a strict successor the resulting U7/T14/R9/Q9 has actual inward000, outgoing low011, E3/12, and matched outgoing E carry.

## Finite progress and unresolved boundary

The selected witness is unchanged and selected-k<selected-j is returned. The surviving strict frame has next low011/back000 and E3/12; this differs from the current low011/back010 and E4/13 frame. There is no unconditional repetition, A-base descent, replaced witness, or blanket no-return statement. A later continuation must match the complete new frame to an existing endpoint or retain its additional boundary conditions.

## Public endpoints and custody

The four public endpoints have15,14,26,32 explicit arguments. The final endpoint uses the complete unchanged32-argument parent. Every local and inherited research predicate is expanded in ImportedAudit.lean.txt, with four complete example calls and four axiom requests. Seven full helper declarations are copied literally from the parent. Both point adaptations are stored as complete forward/inverse edit sequences.

The historical paused note is retained unchanged. The complete packet records current source-only dependencies and the genuine independent ThreeAdvance V2 and ThreeFourNine R1 source reviews. Only Root may execute native stages or decide admission.
