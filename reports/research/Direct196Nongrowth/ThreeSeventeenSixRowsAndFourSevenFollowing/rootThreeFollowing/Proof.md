# ThreeTwelveSevenFollowing

SOURCE_ONLY_UNCOMPILED. The full22 Lean source and its fully applied imported audit are saved unchanged. One source comparison passes310 checks/11 findings. Native compilation and independent review remain separate.

At index i, retain admissibility of F,A,E,D at widths N,N+1,N+2,N+3, the three growing local maps, previous F/A/E values3/12/7, and current reflectedD=0. The conclusion retains incoming lower carries0/1/0, reflectedA=0,8≤D_i≤9, and six correlated rows:

| F_i | A_i | E_i | D_i | lowerF_after | reflectedF_i | lowerA_after | lowerE_after | reflectedE_i |
|---|---|---|---|---|---|---|---|---|
|4|7|10|8|0|0|0|1|1|
|13|7|10|8|1|1|0|1|1|
|5|8|11|9|0|0|0|1|1|
|14|8|11|9|1|1|0|1|1|
|6|9|2|9|0|0|1|0|0|
|15|9|2|9|1|1|1|0|0|

In the D_i=9 rows, the following reflectedD carry is0. In the A_i=9 rows, the following reflectedA carry is also0. All other following reflected bits remain free.

## Argument

Previous-column quotient intervals force incoming lowerF/A/E=0/1/0 and previous reflectedF/A/E=0/1/0. Write kF,kA,kE for following lower carries and bF,bA,bE for current reflected carries. The three growing balances reduce to
A_i+10kF=F_i+3+bF,
E_i+10kA=A_i+3+bA,
D_i+10kE=E_i+7+bE.

The F lower-column bound F_i≤10kF+9 and bF≤1 imply A_i≤13. The reflectedDzero column gives D_i≤9.

If A_i≤6, then kA=bA=0,E_i=A_i+3≤9,kE=0 and D_i=A_i+10+bE≥10, a contradiction. If10≤A_i≤13, then kA=bA=1,E_i=A_i−6∈4..7,kE=bE=0 and D_i=A_i+1≥11, also a contradiction. Thus A_i=7,8 or9.

At A_i7/8, kA=bA=0,E_i10/11,kE=bE=1,D_i8/9. At A_i9, kA1,E_i2+bA,kE=bE0,D_i9+bA; D_i≤9 forces bA0,E_i2,D_i9. The reflected equations force the indicated following zero bits.

For kF0, the first balance and A_i∈7..9 put F_i∈3..6, forcing bF0 and F_i=A_i−3. For kF1, the lower equation gives F_i≥10, forcing bF1 and F_i=A_i+6. These are the six correlated rows.

The source comparison binds all22 caller arguments, all56 arguments in ten helper calls, every output field and proof constructor. It verifies26 unbounded quotient-interval certificates and21 affine identities. Three private helpers are copied literally from the reviewed general D3 module. No orbit search or additional following S guard is used.

The actual D3/D20seventeen application remains a separate original24 attachment; this generic source asserts no actual196 occurrence or global closure. Reproduce.mjs rebuilds and reproduces source comparisons only.
