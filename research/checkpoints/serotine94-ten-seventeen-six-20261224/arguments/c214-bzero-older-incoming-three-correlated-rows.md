# B0 saturated incoming predecessor: exact three correlated rows

SOURCE_ONLY_NOT_RUN. These necessary incoming restrictions do not exclude the B0 branch or resolve P196.

Let a be the same saturated word and A=carry a (LA-1). Its prefix is [14,7+9A,3,9]. On the SAME admissible incoming edge b→a, the retained saturation width theorem gives LA>=9, hence LB>=8 before the calculation. Overflow cannot emit head14: the exact overflow outer equation and source/carry bounds contradict that head. Thus LB=LA and the edge does not grow. Its outer equation gives b0=7, low1=high1=0; the next backward carry equation then forces low2=0.

The remaining exact no-overflow equations are:

    7+9A = 2*b1 + high2
    3+10*(low3+high2) = 2*b2 + high3
    9+10*(low4+high3) = 2*b3 + low3 + high4

Together with the original quotient equations and carry bounds they give precisely:

| A | b0,b1,b2,b3 | low0..4 | high0..4 |
|---|---|---|---|
|0|7,3,11,14|0,0,0,1,1|0,0,1,1,0|
|1|7,8,1,9|0,0,0,0,0|0,0,0,1,1|
|1|7,8,1,14|0,0,0,0,1|0,0,0,1,1|

The Lean proof splits the actual carry A using its inherited bit bound and closes these arithmetic consequences with omega. The saved independent local-row program exhausts all521284 coefficient/carry choices and obtains the same three necessary rows. That is corroboration only: it supplies neither kernel acceptance nor physical realization of arbitrary rows.

The full23 consumer retains its entire B0 width parent. Under the existing q3=9/v high-second carry0 guard, parent.1.2 supplies the same a saturation. The new full7 theorem receives the identical b,a,LB,LA,haB,ba, so no word, width, edge, premise or carry branch is replaced.

The already accepted FourteenSevenIncoming and FourteenPrefixGuard sources were inspected. Their head14 alternatives have second0/9, and the former head7 alternatives have second0/4; they are distinct from the present second7/16 alternatives and were neither reproved nor misapplied.
