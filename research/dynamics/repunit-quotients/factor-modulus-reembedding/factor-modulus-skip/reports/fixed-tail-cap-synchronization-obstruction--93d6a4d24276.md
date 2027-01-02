# No all-time fixed-tail synchronized cap (ordinary, complement, or mixed)

This is an arithmetic obstruction for a restricted architecture, not a proof of any Lychrel claim or a general obstruction to reverse/add. Every actual n can be split into a fixed-length tail; the substantive hypothesis below is the synchronized update of the leading cap.

## Statement

Fix m>=1, S=10^m, and any finite bound J. At each actual original reverse/add iterate write n=B S+t, 0<=t<S, B>0, d=decimal width(B), K=10^d. Let ordinary reversal be R, and R_m padded reversal. Suppose at every clock the actual next cap B' is either
    ordinary: B'=B+R(B)+kappa,
    complement: B'=B-R(B)+K+kappa,
where kappa is an integer with |kappa|<=J. Choice of mode and kappa may vary arbitrarily with time. No actual infinite trajectory can satisfy this hypothesis. In particular the theorem also excludes the more restricted fixed-Q manifold n=B Q^2+E(Q-1), 1<=E<=Q, with exact ordinary cap update, since that is a fixed tail of length 2p with kappa=0.

## Exact cap equations, true width

Write c=R_m(t), v=R(B). The original full integer has true width d+m, and R(n)=c K+v even when t has padded leading zeros. Equating n+R(n)=B'S+t' gives exactly

  ordinary:   v=[c K+t-t'-kappa S]/(S-1),
  complement: v=[(S-c)K+t'-t+kappa S]/(S+1).

All tails here are actual residues 0..S-1, no arbitrary selected incoming carry. The full iterate n increases strictly (R(n)>0), hence tends to infinity and its cap B=floor(n/S) is nondecreasing and unbounded. Therefore d tends to infinity. Eventually d' is d or d+1: B'<=2K+J<10K, and B'>=B by monotonicity of n and integer splitting. There are infinitely many true cap growths g=d'-d=1.

## Exact periodic block reversal, including bounded end correction

General observation: a fraction c0/M with M=S-1 has repeating m-digit block c0 (padded), for 0<c0<M. At c0=0 or M use all-zero or all-nine repeated blocks respectively. A fraction c0/M with M=S+1, 1<=c0<=S, has repeating 2m-digit block c0(S-1), padded. Put P=10^ell for block length ell=m or2m. For true cap width d=ell k+r, 0<=r<ell, the unmodified padded expansion of c0 K/M consists of the r-digit prefix a followed by k copies of the rotated block T (the all-nine convention uses just-below truncation). The exact v in the preceding equations is this repeated-block integer plus an integer e of uniformly bounded magnitude: the change from the floor is bounded by the bounded constant numerator divided by M, with the all-nine convention differing by one. This uses finite J, m and t,t'.

For sufficiently large d, choose a fixed h (depending only on J,m) so the final h repeated blocks can absorb e without carry or borrow into any earlier block. For 0<T<P-1 their distance from both endpoints grows exponentially with h. For T=0 or P-1 the valid v in [0,K) forces the appropriate sign of e. Thus padded reversal B=R_d(v) differs from the unmodified reversed expansion only in its first ell*h digits. The leading coefficient changes by a rational number whose reduced denominator divides P^h.

The constant term of the unmodified reversed expansion is exactly -R_ell(Z)/(P-1), where Z is the unrotated repeating block. Reason: R_ell(T) has its first r digits equal to R_r(a), and cycling those r digits to its end gives R_ell(Z). Therefore the contribution of the final reversed prefix cancels the integer portion of 10^r R_ell(T)/(P-1). This applies also to constant blocks 0 and P-1. The bounded end correction changes only the leading coefficient, not this constant. For the ordinary mode Z=c, so R_m(Z)=t. For complement mode Z=(S-c)(S-1), explicit padded block reversal gives R_(2m)(Z)=(t+1)(S-1). Indeed Z=(S-c-1)S+c and R_m(c)=t, R_m(S-c-1)=S-1-t.

Consequently at every sufficiently large d there is an EXACT literal rational representation
  ordinary:   B=(alpha K-t)/(S-1),
  complement: B=(alpha K-(t+1))/(S+1).
The rational alpha has denominator dividing a uniformly bounded power of ten. In ordinary mode the unmodified alpha is the integer R_m(T). In complement mode the unmodified alpha is R_(2m)(T)/(S-1), an integer because T=b(S-1) for some integer 1<=b<=S and R_(2m)(b(S-1))=(S-1)(S-R_m(b-1)). Corrections to alpha multiply the leading block difference by (S-1)/P^h or (S+1)/P^h as applicable.

## No eventual mode switches or nonzero corrections

Substitute the exact representation and v into the specified update:
  ordinary gives B'=[(alpha+c)K-t'-kappa]/(S-1);
  complement gives B'=[(alpha+c+1)K-(t'+1)+kappa]/(S+1).

At every large d, compare with the next exact representation (K'=10^g K). Cross-multiplying denominators, the difference of leading coefficients times K equals a uniformly bounded constant; the leading coefficients have denominators dividing a fixed power of ten. Therefore for all sufficiently large d both the leading coefficient equality and constant equality must hold separately. This is a literal statement at each large d, not merely a comparison of formal polynomial functions.

If the mode stays the same, the constant equality forces kappa=0. If ordinary switches to complement, the constant equality requires 2t'+kappa(S+1)=S-1. No t' in [0,S-1] is integral for any kappa: kappa=0 gives half-integer, kappa>=1 gives negative t', kappa<=-1 gives t'>=S. If complement switches to ordinary, the equality requires 2t'=(S-1)(1-kappa), possible only at the extreme tails t'=0,kappa=1 or t'=S-1,kappa=-1. Such a switch cannot be followed by a return switch, and in fact subsequent ordinary mode with kappa=0 cannot have t' extreme (see below). In any event, beyond a finite age the mode is fixed, and kappa is zero in all remaining clocks.

## No infinite trajectory in either exact zero-correction mode

In ordinary mode at kappa=0, t=0 would force v<=0 and t=S-1 would force v>=K, so neither is admissible. Thus repeating residue b=c*10^r mod(S-1) belongs to 1..S-2. In complement mode c0=S-c in 1..S gives b=c0*10^r mod(S+1) in 1..S. In both modes the final correction is now
  ordinary: e=(b+t-t')/(S-1),
  complement: e=(b+t'-t)/(S+1),
necessarily e in {0,1}, since t,t' lie in [0,S-1] and divisibility holds. Only one final block is modified, since T is neither all zeros nor all nines. In particular:
* e=0: alpha integer; the tail strictly increases t'=t+b in ordinary mode, or strictly decreases t'=t-b in complement mode.
* e=1: alpha has *nontrivial* reduced denominator exactly 10^(z+1), where z is the number of trailing nines of T (z<ell). For reversal of T+1 the difference of reversed blocks is 11*10^(ell-1-z)-10^ell (this formula includes z=0). Multiplication by (S-1) or (S+1), each coprime to ten, and addition of the integer unmodified alpha preserve this reduced denominator.

Exact same-mode leading equality is
  ordinary:   10^g alpha'=alpha+c,
  complement: 10^g alpha'=alpha+c+1.
If a nontrivial power-ten denominator ever occurs, adding an integer preserves its exact denominator exponent; each true growth g=1 increases it by one. The exponent is bounded by ell, while there are infinitely many growths. Contradiction. Thus e=0 at all clocks of the infinite remaining trajectory. Then its strictly monotone bounded integer tail t also gives a contradiction.

This completes the all-m, all-finite-J, arbitrary mixed-mode obstruction. It does not exclude rank changes of S, unbounded corrections, different leading-cap recurrences, or other Lychrel constructions.

## Independent small graph diagnostic (not required by the proof)

For n=B Q^2+E(Q-1), fixed Q=100, the exact required next E' in 1..Q is uniquely (E+[Q-R_p(E-1)]10^d) mod(Q+1), with zero excluded. Padded reversal gives the cap for each (E,d mod4). Exact affine coefficient matching over those 400 potential states yields 352 valid states and 87 edges, no directed cycles. The universal argument above supersedes any need to widen Q.
