# Contact-aware complementary cyclotomic Q exchange

A genuine exact same-next edge at the asymmetric Q phase. Finite source rank transfer only; no recursive width growth is claimed.

Set x=10, u>=4, X=x^u, rho=X^2-X+1. Let S_old be pal binary, padded length (n-2)u, with all runs aligned to u-blocks, each 1-run a multiple of 2u and >=4u, all internal 0-gaps >=4u, outer zero runs j=j_b u with j_b>=4. S_old nonempty. Put S_big=rho S_old. As in the generalized cyclotomic exchange, S_big is binary pal padded n*u, with outer j unchanged and runs/gaps at least u. Define Z=S_big/U_u, a pal base-X binary word of n blocks; its block entries are z_i=0 or1.

Choose C'=X+T where C'-1 has the decimal grammar
~~~~
1 (d+2) W d, 1<=d<=7, W palindrome of u-2 digits.
~~~~
Thus T has u digits, starts d+2<=9, units d+1>=2, 2<=T<=X-2 (indeed leading <=9, last <=8). Let Phi(C')=10^(u+1)-R_(u+1)(C'-1). From the generalized Q grammar,
10C'+Phi(C')=K=11(2X-1).

Define
~~~~
M_Q=(n+1)u-1,
Q_small=100 M_(M_Q)+90 C' S_big.
~~~~
Then actual reverse-add gives
~~~~
F=11 X^(n+1)-11 X^(n-j_b+1)-99+9 K S_big.
~~~~

For lifted coefficient C_L, choose V=C_L-1 of length c=3u+1 with
~~~~
xV - R_c(V) = rho P_0
P_0 = x^(u+1)+2x^u-2x-1.
~~~~
At polynomial level rho P0 is exactly anti reciprocal degree3u+1:
~~~~
x^(3u+1)+2x^(3u)-3x^(2u+1)-3x^(2u)
 +3x^(u+1)+3x^u-2x-1.
~~~~
Take V's leading digit1; remaining reflected-adjacent digit differences prescribed by coefficients of this anti polynomial. Explicitly if p_i are these coefficients, choose lower-index digit v_i=4 and its partner v_(c-2-i)=4-p_(i+1) for i<c-2-i; self center coefficient0, choose4. The independent choices lie1..7, v0=4, so C_L units5 and c digits. Since rho(x^(u+1)+x)=x^(3u+1)+x,
~~~~
10 C_L + Phi_c(C_L)=rho K.
~~~~
Now set
~~~~
M_L=(n-1)u-1,
A_L=x^(2u+2)+1,
B_L=A_L+99,
Q_large=A_L x^(M_L)-B_L+90 C_L S_old.
~~~~
Both Q_large and Q_small have exact true width (n+1)u+2, both trail exactly two zeros, and f(Q_large)=f(Q_small)=F (all nonpalindromic). Thus an actual safe commonfuture rank exchange M_L->M_Q, difference2u, with larger pulse/outer cap on the smaller nominal rank side. The old mask is separated; the expanded mask can have adjacent active u-block transitions, handled exactly below rather than using a false isolated-run assumption.

## True block normalization of Q_small at contact

Q_small/10= X^(n+1)-10+C'(X-1) Z.
Let sigma_i=z_(i-1)-z_i with padded 0 beyond both ends. Then (X-1)Z has coefficient list sigma. The lower block signed contribution of C'=X+T is q_i=T sigma_i+sigma_(i-1). Include additional -10 at i0 and top+1 at i=n+1. The signed normalization convention is
~~~~
d_i=q_i-beta_(i-1)+X beta_i, 0<=d_i<X.
~~~~
At first low block q_0=-10 sets beta0=1, carried through initial zero blocks to first rise. For later blocks, if sigma_i=+1 the sign is positive (T>=2), beta_i=0; if -1 negative, beta_i=1. If sigma_i=0 and previous transition nonzero then q_i=+/-1, retains corresponding state; otherwise q_i=0 retains beta. Incoming beta respected at first rise. Hence beta polynomial on blocks0..n is exactly Z+U_(j_b)(X), top beta_n=0.

With K0=x^(u-1)=X/10, every lower block except i0 has *exact* decimal reversal
~~~~
R_u(d_i)=R_u(T) sigma_i+(X-1) beta_i+
 K0 [sigma_(i-1)-beta_(i-1)+beta_i].
~~~~
Here sigma=+1 gives d_i=T-1 or T-2, units T>=2 permits literal subtract without further borrow; sigma=-1 gives d_i=X-T or X-T+1, complement of T-1 or T-2; at first rise d_i=X-T-1, complement of T. For sigma=0, previous transition +/− yields d_i=1 or X-2 respectively, otherwise0 or X-1. All cases fit formula even immediately adjacent block transitions. At i0 d_0=X-10 and its true padded reverse is K0-1; formula would predict X-1+K0, so subtract X at that block.

Top block is the single actual leading digit1 (not padded to u). Thus true R(Q)=R(Q/10)=1+x times the reversed lower block sum, with reversal over degree n in X. Sigma is anti reciprocal degree n because Z pal padded n. Let Bstar=rev_n(beta)=XZ+X^(n-j_b+1)U_(j_b)(X). Both sigma_n and beta_n zero, so shifted terms reflect via division by X. Summing the block formula and its low correction gives
~~~~
R(Q)=1-(10 R_u(T)+1)sigma+11(X-1) Bstar-10 X^(n+1)
    =X^(n+1)-11X^(n-j_b+1)+1+[11X-10 R_u(T)-1]sigma.
~~~~
Since C'-1=X+(T-1), R_(u+1)(C'-1)=10R_u(T)-X+1 (units T>=2), bracket is Phi(C'). Add Q=10 X^(n+1)-100+10 C' sigma, yielding F. No isolated run transfer assumption used; arbitrary adjacent block transitions included.

## Separated Q_large reversal

Use general pal-mask derivative reversal formula proved in earlier packet. Here A=A_L has width a=2u+3, B0=B_L with B0-1 width b0=a, C=C_L has c=3u+1, and pulse mask Z_L=x S_old. All runs/gaps>=4u, j_Z=j+1, so true separated normalization applies. Padded reflection R_(M_L-1)(Z_L)=x^(u-3) S_old, as the original S_old padded length is (n-2)u. Outer A is palindrome, R(A)-B0=-99. Phi_a(B0)=x^(2u+1)-1 (B0-1=x^(2u+2)+99). Hence A+Phi(B0)=11x^(2u+1), and source's high reflected cap term is 11x^(M_L+a-1-j_Z)=11X^(n-j_b+1). Body coefficient
~~~~
9[C_L x S_old+x^(a+1-c)Phi(C_L)x^(u-3)S_old]
=9[10C_L+Phi(C_L)] S_old=9K S_big.
~~~~
All terms give F exactly.

## Actual widths/safety

Q_small/10 positive with leading1 and true width (n+1)u+1: its inner product term <2X^(n-j_b+1), tiny compared to X^(n+1), and low -10 is dominated. Q_small has one additional trailing zero, actual width (n+1)u+2, exactly two trailing zeros because low block X-10 ends90. For Q_large the leading A_L x^(M_L) has exponent (n+1)u+1 with digit1; its pulse coefficient width c=3u+1, S_old true width (n-2)u-j, shift1, hence far below leading cap given j>=4u. Low B_L ends100, pulse trailing >=j+1, so exactly two trailing zeros. Same true width. Thus both nonpal.

F high term11X^(n+1); its perturbation -11X^(n-j_b+1)+K sigma is positive since sigma>=(X-1)X^(n-j_b-1) and K=11(2X-1) (X>=10^4), and <11X^(n-j_b+1) by upper bound Z<X^(n-j_b)/(X-1). Therefore F begins11, same width; its tail01 comes from -99, so F nonpal. This completes actual safe common-next identity but no recursive width drift.