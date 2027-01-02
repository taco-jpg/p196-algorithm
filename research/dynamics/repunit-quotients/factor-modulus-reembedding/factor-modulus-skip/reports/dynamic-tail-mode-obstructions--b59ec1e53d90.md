# Two exact dynamic-mode cap grammar obstructions

Arithmetic checkpoint; neither result is an impossibility theorem for general dynamic tails or decimal Lychrel numbers. Both are complete for the particular explicitly stated grammars. No all-time recurrence was found.

## A. Canonical two-digit tail shifts with mode switching

Use the actual split n=B S+t, S=10^m, and d=width(B), K=10^d. Let R denote ordinary reversal, R_j its j-digit padded version. A source is in mode F when m=0 mod4, t=a(S-1)/101; in mode P when m=2 mod4, t=a(S+1)/101-1; 1<=a<=100. Both are integers in the actual tail range. Let f(a)=100-R_2(a-1), an involution of 1..100. In mode F, R_m(t)=f(a)(S-1)/101 by reversing its repeated four-digit block 99a. In mode P, t consists of an odd number of alternating two-digit blocks a-1,100-a,a-1,...; hence R_m(t)=(101-f(a))(S+1)/101-1.

Admitted transitions are either:
* keep mode/tail width, B'=B+R(B) in F or B'=B-R(B)+K in P, and canonical a'=a_fixed;
* switch mode and increase m by2, a'=101-a_fixed, and require 100B'=B+R(B)+1-a' in F or 100B'=B-R(B)+K+1-a' in P.

For F, a_fixed=(a+f(a)K) mod101; for P, a_fixed=(a-f(a)K) mod101. Zero is inadmissible in this canonical grammar. Write D=a-a_fixed in F, D=a_fixed-a in P. Equating the actual original n+R(n) to either proposed new split yields exactly
    v=R(B)=(f(a) K+D)/101.
The switched path gives the same v: this follows by substituting a'=101-a_fixed into the new tail and the correction 1-a'. Thus B is uniquely the d-digit padded reverse of v if v lies in (0,K) with nonzero units.

For d=4k+r, X=10^(4k), R0=10^r, let q=f(a) R0 div101, b=f(a) R0 mod101, e=(b+D)/101 (0 or1). Put T=99b, A=R_4(T+e), H=R_4(T), w=R_r(q). The padded v is q | T^(k-1) | (T+e). Therefore, over common denominator M=9999*10000, literal affine numerator coefficients (constant, X) are:
    v: ((9999e-T)*10000, (9999q+T)*10000);
    B: (-10000 H R0+w M, (9999A+H) R0).
B is actual d digits iff A>=1000 for k>=1. Exact graph states (mode,a,r), proposed transition determines cap update affine numerator B+v (F) or B-v+K (P), plus 1-a' if switched. Its true width is d+g, g=0 or1; switch divides by100 and makes new cap width d+g-2. Compare exact affine coefficients after shifting X by 10^(4 delta_k), and factor100 for switch. All successful graph edges are valid identities in the symbolic large-width regime. The supplied checker enumerates 704 valid states,348 edges (174 switch,204 true growth), no directed cycles, longest path4. For d>=20 (X>=10^20), no accidental different affine coefficients can cause equality: before clearing possible factor10000 from shift back, absolute constants are <3*10^11 in cap update, <2*10^13 in scaled target; after clearing factor10000 their difference has magnitude <3*10^17. Likewise width threshold differences are exact for X>=10^20. Nonzero integer slope difference therefore cannot cancel. This proves exact large-width graph completeness.

The exact finite graph at d=1..24 uses the literal v formula, actual cap reversal, divisibility by100 when switched, and exact equality to the next predicted cap. It has4224 valid states,2001 edges, no cycles. Every trajectory staying d>=20 can have at most4 edges there. An infinite candidate must therefore enter d<20; whenever it later crosses upward into d=20 it can reach at most d=24 at subsequent high-width steps (each increases by at most1). Thus the exact finite graph then covers it, impossible. The checker also replays all finite graph edges against two actual tail widths of proper parity,4002 literal original steps, of which3910 sources are nonpalindromic. Safety was not used to exclude the graph. Scope excludes no other dynamic tail or normalization rule.

## B. Fixed two-digit tail with one-leading-digit ordinary correction

Fix S=100, n=B S+t (0<=t<100), d=width(B), K=10^d. Consider any actual orbit claimed to obey
    B'=B+R(B)+j K/10+kappa,
where j is an integer in [-9,9] and kappa is any bounded integer (bound independent of time). No such orbit can be infinite (this statement is specific to S=100, ordinary cap law and one leading digit).

Original arithmetic implies v=R(B)=[C K+t-t'-100 kappa]/99, C=R_2(t)-10j. For all sufficiently large d, 0<=C<=99 is necessary from 0<v<K and bounded correction. Put u=R_2(C)=t-j, with the necessary exact digitwise condition C=R_2(t)-10j (it is important not to omit this condition when constructing the graph). Padded reversal of the bounded-end-corrected repeating two-digit block gives
    B=(alpha K-u)/99,
where alpha has denominator a uniformly bounded power of10. This is the same literal periodic-block argument as in the fixed-tail synchronization checkpoint; the unmodified repetition is the decimal expansion of C/99, with all-zero or all-nine convention for endpoints C=0,99. A bounded final correction changes only a bounded number of trailing blocks, hence only the leading coefficient of B, not its constant.

Substitute into the actual cap update and compare with next representation at large d:
    u'=u-t+t'+kappa=t'-j+kappa,
    alpha' 10^g=alpha+C+99j/10.
Thus j'=j-kappa. Both equations are exact for sufficiently large d, by bounded constants and bounded coefficient denominators. Since actual n increases unboundedly, infinitely many g=1 occur while d never decreases. If alpha ever has reduced denominator 10^z, z>1, adding a number with denominator dividing10 preserves z, and every growth increases it by one. This is incompatible with the uniform bound. Hence all states of any infinite sufficiently large-width trajectory have alpha denominator dividing10.

In the reversed periodic word this means the bounded correction changes only its last decimal digit (if a bounded h-block correction changes the reversed leading block by Delta, reduced denominator <=10 means Delta divisible by 10^(2h-1), as 99 is coprime to10). Thus use r=d mod2, b=C 10^r mod99 (b=99 for C=99 all-nine convention), e in [-9,9] with 1<=b_units+e<=9, and
    v=[C K+99e-b]/99,
    10alpha=10R_2(b)+99e,
    B=[(10alpha)K-10u]/990.
Nonzero final digit of v ensures actual d-digit cap for sufficiently large d. All such states (u,j,e,r) with t=u+j within 0..99 and the exact no-borrow condition C=R_2(t)-10j are admissible candidates. The tail equation t'=t+b-99e-100kappa implies u'=u+b-h*99 with h=e+kappa. Thus choose u' in [0,99] congruent u+b (two endpoints possible when residue zero), h=(u+b-u')/99, kappa=h-e, j'=j-kappa. Use integer coefficient 10alpha' from the displayed exact update, respecting actual width (leading boundary equality uses sign of -10u'). Infer e' and test next state membership. This enumerates every possible transition of an infinite large-width candidate by the preceding necessary constraints. The supplied checker obtains18000 states,5035 exact edges, no cycles; it also replays every edge for two actual cap widths of matching parity,10070 literal original steps (9520 nonpal sources). As an infinite orbit would eventually stay at large width, acyclicity rules out this architecture. We do not claim exclusion for other tail widths, more than one leading digit of correction, or different auxiliary cap laws.

All graph counts can be independently replayed with the accompanying JS; graph enumeration is finite and exact for these stated grammars, not finite trace extrapolation.
