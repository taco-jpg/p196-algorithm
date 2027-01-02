# Cross-width same-next equality forces the shorter odd center to be 0 or 18
Attribution: the earlier exact cross-width transducer in packet f01db7daa70929e6228340c3e9e6016d594656f1 already implies this via its `bothWidthGraphSource` and `bothWidthGraphData` (endEven states20,0,139,159). The following is a direct all-width integer proof needing no transducer.

For a true shorter decimal width L and true longer width L+1, suppose their original reverse-add integer outputs are equal. Write full mirrored raw pair-sum coefficients q_i of the shorter input (i=0..L−1), p_i of the longer (i=0..L), each in 0..18. These include every original digit column; q_i=q_(L−1−i), p_i=p_(L−i). Extend q_L=q_−1=0. Since reverse-add is exactly evaluation of the full raw pair-sum polynomial at10, equality means sum (q_i−p_i)10^i=0, i=0..L.
Define integer discrepancy carries e0=e_(L+1)=0, recursively e_(i+1)=(q_i+e_i−p_i)/10. Divisibility of each numerator follows inductively by reducing the remaining equality modulo10, and final e_(L+1)=0 follows from equality. For each i, p_i=q_i+e_i−10e_(i+1); by induction e_i∈{−1,0,1}, since q_i−p_i∈[−18,18] and integral quotient of an integer in [−19,19] by10 is −1,0,1. No free carries or alternative padded reversal assumed.

For i=0..L put a_i=e_i,b_i=e_(L−i+1), with a_(L+1)=e_(L+1),b_(L+1)=e0. Reflect the p coefficient formula and use q_(L−i)=q_(i−1). It gives
q_i−q_(i−1)=10(a_(i+1)−b_i)+b_(i+1)−a_i.
Reduce modulo9 and telescope from q_−1=0,a0=b0=0:
q_i ≡ a_(i+1)+b_(i+1) (mod9).
If true shorter width is odd L=2m+1, then q_m=2·central digit is even, and a_(m+1)=b_(m+1)=e_(m+1). Accordingly q_m≡2e_(m+1) (mod9), with q_m∈[0,18] even and e∈{−1,0,1}. The only possibilities are q_m=0 or18,e=0; q_m=2,e=1; q_m=16,e=−1. But p_m=q_m+e_m−10e_(m+1) makes q_m=2 impossible (p_m<=−7), and q_m=16 impossible (p_m>=25). Thus q_m∈{0,18}, i.e. the original true odd center digit is 0 or9. No claim about actual palindrome status, repeated aliases, or Lychrel existence. This rules out the proposed shifted-palindrome cross-width reset with shorter odd center2.

Existing finite graph corroboration: endEven denotes longer even source and shorter odd source in the earlier graph. Decode s as fl+2fh+4gl+8gh+16lag. Its accepting true shorter odd center Q=lag+10gh−gl is 0,0,18,18 at states20,0,139,159. Analytic argument above subsumes that center restriction directly.


Independent root local arithmetic/graph replay: PASS. Exact reviewed packet `84eda31fb45df68dd33cb6622a4500e87efc402e`.
