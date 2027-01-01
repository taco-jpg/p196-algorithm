# Multi-stock affine-cut reversal and exterior cap renewal
Researcher 1022, 2027-01-01. Exact paper proof and reproducible Python arithmetic, NOT a kernel-accepted result or Lychrel seed. Distinct from complementary degree-two minimal-cap work: arbitrary finite degree, noncomplementary stocks, unequal affine widths, signed borrows, coefficient births/deaths. Lean 4.19 unavailable in authoring runtime; abstract consumer source is a draft.

## Exact all-width reversal
Fix p>=1, B=10^p, M=B-1, X=B^k. Let P(X)=sum_i c_i X^{lambda_i}, 0=lambda_0<...<lambda_d=Lambda, leading coefficient positive, with denominators dividing M times a power of 10. Include zero constant if absent. Assume P(B^k) integral for cofinal integer k. Write c_i=a_i*10^{e_i}/M, E_i=p*k*lambda_i+e_i, w_i=E_{i+1}-E_i. Can take e_0=0: for large k all positive-slope terms have nonnegative 2- and 5-adic valuations, so integrality forces denominator of c_0 prime to ten and hence dividing M. Eventually all gaps grow and have fixed residues mod p.

Set q_{d-1}=a_d mod M and q_{i-1}=(a_i+10^{w_i}q_i) mod M in 0..M-1; q_{-1}=0 by integrality. H_raw=(a_d-q_{d-1})/M, D_i=(q_i*10^{w_i}+a_i-q_{i-1})/M. Telescoping proves P(B^k)=H_raw*10^{E_d}+sum D_i*10^{E_i}.

Normalize low to high with b_0=0. For sufficiently large gaps, b_{i+1}=-1 precisely if q_i=0 and a_i-q_{i-1}+M*b_i<0, otherwise zero. Nonzero q_i<M is strictly between the two block endpoints and the bounded correction cannot change this. Define Q_i=q_i-M*b_{i+1}, H=H_raw+b_d. This includes the actual all-nine Q_i=M born by a borrow, not silently reduced mod M. Select t_i>=0 congruent to w_i mod p large enough that C_i=(Q_i*10^{t_i}+a_i-q_{i-1}+M*b_i)/M is integral in [0,10^{t_i}). Existence follows from strict fractional slope for 0<Q_i<M, nonnegative constant for Q_i=0, negative constant for Q_i=M. Require w_i>=t_i+p at every block, an explicit finite threshold on k. The normalized block is exactly Q_i*(10^{w_i}-10^{t_i})/M+C_i, i.e. copies of padded p-digit Q_i followed by padded t_i-digit C_i. All positions including true center and boundaries are covered.

H>=0 by positivity. If H>0 set h=digits(H). If H=0, Q_{d-1}>0 (otherwise a_d=0) and h=minus the number of leading zeros of padded Q_{d-1}. True width is E_d+h. For padded reversal R_j of j digits, R_0(0)=0, ordinary reversal is exactly
```
rev(P(B^k)) = (R_h(H) if H>0 else 0)
  + sum_i [(R_{t_i}(C_i)+R_p(Q_i)/M)*10^{E_d-E_i+h-t_i}
           -(R_p(Q_i)/M)*10^{E_d-E_{i+1}+h}]
```
If H=0 reverse the E_d-digit padded word and divide by 10^{-h} to remove artificial trailing zeros. No padded leading digit is part of ordinary reversal. Negative offsets are absorbed in rational coefficients.

**Slope-spectrum rigidity.** Reversal has only reflected slopes Lambda-lambda_i, so the next polynomial has support in S union (Lambda-S), where S is initial support with zero included. Lambda cannot disappear because both summands are nonnegative for cofinal k. The envelope is reflection closed, so the same envelope bounds every clock's support; no arbitrary macroscopic growth-rate births, regardless of intermediate coefficient births/deaths, phase offsets or complementarity. This does not exclude varying offsets or families outside the affine-cut class.

**Actual macro test.** Verify P_T(X)=P_0(B^g X), g>0, by rational coefficient equality. At each phase require P_t-rev(P_t) nonzero as polynomial; for highest coefficient A at degree j, |A|*X>sum_{i<j}|c_i| implies nonzero for X>=1. Take a single k_min meeting all explicit reversal and safety thresholds. Exact induction over macro repeats gives the actual finite seed P_0(B^k_min) and every ordinary step nonpalindromic. No such macro was found.

## Exterior cap law and obstruction
For cofinal families with all positive exponent positions tending to infinity, lower terms negligible relative to leading term, stable leading germ and actual width change g_t in {0,1}, let u_t be normalized real leading mantissa in [0.1,1], C_t the rational constant coefficient in Z[1/M] with denominator dividing M, i.e. stable low residues. Terminating mantissas retain actual zero-tail or nine-tail germ. Define Phi(C)=0.d_0d_1... for low residue digits of C. With s=M*C, one digit is d=(-s) mod10 and s'=(s-M*d)/10. Outside [-M,0] s moves strictly toward it without crossing it; inside, padded p digits of -s read low-first repeat (after p digits state equals s). If the real leading germ is prefix A of length h then repeated p-digit r in [0,M], its rational 10-adic value is Psi=R_h(A)-10^h*R_p(r)/M. These follow from finite residue identities and geometric series. Actual normalized values and stable residues of n+rev(n) yield
```
u_{t+1}=(u_t+Phi(C_t))/10^{g_t}
C_{t+1}=C_t+Psi(u_t;germ_t).
```
In the second equation two rationals with denom dividing M agree mod every power of ten, hence equal. True g at equality u+Phi(C)=1 must come from physical full family, not arbitrary calendar.

**Unconditional cap-free leading-run obstruction.** If M*u_t integral for L consecutive clocks, then M*Phi(C_t) integral for each adjacent pair. The resulting real grid has unique pure periodic digit expansion except endpoints 0 and 1 whose constant all-zero/all-nine germs are forced; thus -1<=C_t<=0. At each leading clock M*Psi=-R_p(M*u_t)<=-1 because u_t>=0.1. Comparing first and last of L-1 bounded integer s states gives L-2<=M. Thus no infinite cap-free leading family for ANY degree, any coupled stocks or actual growth calendar. p=3 gives L<=1001. This is not a no-go for cap-bearing families.

**Exact cap-budget balance.** Let h_t=min{h>=0: M*10^h*u_t integer}, l_t=min{l>=0: M*10^l*Phi(C_t) integer}. These are minimal decimal preperiod lengths even for either terminating germ. H_t=max(h_t,l_t), A_t=M*10^{H_t}*(u_t+Phi(C_t)) positive integer, c_t=min(H_t+g_t,v10(A_t)). Then h_{t+1}+c_t=H_t+g_t exactly. If h_t!=l_t, the larger positive preperiod summand is nonzero mod10 at common scale, the other divisible by10, so c_t=0. Telescoping:
```
h_T + sum c_t = h_0 + sum g_t + sum max(0,l_t-h_t).
```
Any returning cap must pay every physical width-growth digit and every positive lower-cap overhang through synchronized cancellation. A bounded-cap family with infinitely many growths cannot permanently avoid such cancellations. If C returns, sum Psi=0; each Psi is nonzero because leading germ positive, so both signs necessary. If h uniformly <=H, the first equation bounds Phi on M*10^H grid and therefore C in [-10^H,10^H-1]. A one-signed charge sequence cannot persist indefinitely. These are degree-independent obstructions, not a sufficient construction.

## Evidence and limitations
Python evaluator: 10,800 actual integer reversal/width checks, 300 randomized families times 12 clocks times 3 scales; p=1 and 3 for regression, unequal cuts, signed cap offsets and zero/all-nine stocks. Fixed-p=3 scout: 200 noncomplementary initial aligned three-stock families, 29,852 exact full-polynomial transitions, one identically palindromic phase, zero coefficient cutoffs, no verified macro within 150 clocks each. No extrapolation from finite scout. Abstract Lean consumers drafted with Std only; full decimal bridge and actual compiler evidence remain absent. No accepted proof of decimal Lychrel existence.