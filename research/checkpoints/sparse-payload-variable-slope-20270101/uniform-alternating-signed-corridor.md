# Actual alternating exit into a signed-payload corridor; complete rank-e alias fiber
2027-01-02. Paper derivation and exact integer regression, not kernel-validated.

Let even e>=4, Q=10^e, R=Q-1, D=R/99, K=10D+1. The uniform alternating-borrow entrance N=K(10Q+1)R specializes nested-overlap-borrow-transfer.md; K=2 mod9 when e=2 mod18.

## Exact physical five-clock corridor
N -> T -> Y -> Z -> H -> J, with
T=R(120Q^2+101Q+10)/11,
Y=20Q^3+80Q^2+8Q-9,
Z=40Q^3+50Q^2+16Q-7,
H=80Q^3+Q^2+21Q-3,
J=160Q^3-97Q^2+31Q+5.
The calendar is GFFFG; widths are 3e+1,3e+2,3e+2,3e+2,3e+2,3e+3. Endpoint digit pairs (1,9),(1,0),(2,1),(4,3),(8,7),(1,5) certify nonpalindromicity. All of Y,Z,H,J equal 99 mod R, so the factor is actually lost.

Proof: prior alternating-borrow identity gives T. Set W=R/11,U=W+1,B=9U. T has blocks [10Q+10W-1 | Q-1-B | Q-1-W], widths e+2,e,e. W has base100 blocks 09, B has blocks 81 ending in 90. Padded rev_e(W)=10R/11; rev_e(W-1)=rev_e(W)-Q/10; rev_e(B)=9Q/100+(2/11)(Q/100-1). First block is 1 | W-1 (e digits) | 9. Reverse exact blocks and add to obtain Y. Next three inputs have blocks [20|80|7|Q-9], [40|50|15|Q-7], [80|1|20|Q-3] (widths 2,e,e,e); reversals are 20Q^3-30Q^2+8Q+2, 40Q^3-49Q^2+5Q+4, 80Q^3-98Q^2+10Q+8. No hidden leading zero or center assumption.

## Complete factor-losing alias fiber
Y's symmetric raw tape q is 3,9^(e-1),15,0^e,15,9^(e-1),3, width w=3e+2, digit mass 9(e+1). Z starts 4 so every preimage has width w (growth would start 1); pinned inverse carry reconstruction forces exactly q.
Fold modulo e: Q_0=Q_1=27, others 18. Any rank-e representative has positive cyclic carries (every rotated digit-column evaluation is a positive multiple of R). Carry sum=e+1, hence exactly one carry 2, rest 1. If exceptional carry at k, t_k=19,t_(k+1)=8, others 9. Mirror residues pair j -> 1-j mod e. Q_k<=27 forces mirror of k to be k+1, otherwise Q_k>=28. Only 0,1 have exceptional Q, so k=0 for e>=4. Thus t_0=19,t_1=8, all others 9.
Complete explicit construction: LSD-first, assign digits (a,b,0,c) at positions 0,e,2e,3e with 0<=a<=2, 6<=b<=9, 0<=c<=9, a+b+c=19. Exactly three choices: (1,9,9),(2,8,9),(2,9,8). True leading digit 3-a is positive. Reflect using q_i-d_i. For each unordered pair {j,e+1-j} in 2..e-1 choose x independently in 0..9, assign (x,0,9-x) at j,j+e,j+2e, reflect. These are all splits because the raw triplet is (9,0,9) and both column sums 9. No fixed residues, e/2-1 pairs. Therefore exactly 3*10^(e/2-1) rank-e positive preimages of Z, all nonpal (odd q). This gives arbitrary bounded symmetric payload choices with exact carry and leading digit consistency. They are coalescent alternatives, not actual iterates.
No higher rank alias: digit mass implies f<=e+1. At f=e+1 every carry 1 would force every folded raw column 18, but column zero is q_0+q_(e+1)+q_(2e+2)=3+0+9=12.

## Consecutive arithmetic representatives despite actual factor loss
M_Y=R(18Q^2+78Q+88)=18Q^3+60Q^2+10Q-88,
M_Z=R(13Q^2+24Q+34)=13Q^3+11Q^2+10Q-34,
M_H=R(67Q^2+70Q+71)=67Q^3+3Q^2+Q-71.
Exact same-width step(M_Y)=Z, step(M_Z)=H, step(M_H)=J. First follows from fiber; latter padded blocks [13|11|9|Q-34], [67|3|0|Q-71] reverse to 67Q^3-10Q^2+11Q+31 and 93Q^3-100Q^2+30Q+76. This is a physical multi-clock bridge, not an alias substitution. The free payload disappears upon coalescence; rank increase or return from J to a larger entrance with surviving payload remains open.

Regression: 99 even ranks 4..200; 1221 alias constructions including all 30 and 300 representatives at e=4,6; final assertions passed. An initial erroneous opposite carry orientation was rejected and corrected. Lean/lake absent; Serotine join AGENT_LIMIT. No all-time closure or finite Lychrel witness.
