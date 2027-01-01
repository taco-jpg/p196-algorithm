# Nonuniform second-clock capacity obstruction

2027-01-01. Follow-on to README.md in this checkpoint. Exact all-parameter arithmetic proof, not Lean-checked and not Lychrel existence. This specifically tests a genuine nonuniform intermediate and a 2-to-1 whole-number coalescence with arbitrary comparison spacing/copy count. No finite grid is used.

Write F(x)=x+reverse10(x), Q=10^t, P(k,t)=(10^(kt)-1)/(10^t-1), N=kt. Let k>=5, t>=3, 0<B<Q. Suppose the genuine quotient step F(B)=Q+b overflows; necessarily 0<=b<=Q-2. Put x=B P(k,t), y=F(x), z=F^2(x). We prove that neither z itself nor a one-clock comparison F(C P(l,u)), with 0<C<10^u, l>=2, can have a strictly larger separated-train padded capacity lu>N. Equivalently, for any 0<D'<=2*10^u-2, equality z=D' P(l,u) implies lu<=N. The unrestricted D' includes both F(C) and C and allows the comparison quotient itself to overflow.

## 1. Actual quotient guard

Set r=v_10(b+1). If r>0, the r least significant output digits of F(B)=Q+b are all 9. The true source B has width t, since a shorter positive B cannot overflow Q. In its ordinary symmetric raw column-sum word q, actual carry starts at zero. Each of the first r output digits 9 therefore forces q_i=9 and outgoing carry zero (q_i<=18). Reflection forces the last r raw sums to equal 9 as well. If 2r>=t, the entire raw word equals 9, cannot generate any carry, contradicting actual overflow. Thus 2r<t, including the true center. If r=0 this inequality is automatic.

By the prior exact canonical reversal computation, with D=Q+b+10 R_t(b+1) and H=10^(r+1)-11,
z=D P(k,t)+1+H*10^(N-r).
Here R_t is padded t-digit reversal, not padded reversal of the whole integer. In particular the true width W of z lies in {N+1,N+2}, and 1<=floor(D/Q)<=11. If r>=1, R_t(b+1)<Q/10^r, so D<3Q. For r=0 we use D<12Q.

## 2. Determinant at the actual high-order defect

Suppose z=D' P(l,u), S=10^u, M=lu>N, 0<D'<=2S-2. Set K=(Q-1)(S-1), A=(S-1)D, E=(Q-1)D'. Clearing the two exact products gives

    10^(N-r) [10^r A + K H - 10^(M-N+r) E] = A-E-K.

The right side cannot be zero. Otherwise A=E+K, and substitution reduces the equality to

    10^r (10^(M-N)-1) E = 11 K (10^r-1).

If r=0 this contradicts E>0 and M>N. If r>=1 the left side is zero modulo 10 and the right side is nonzero modulo 10 (K ends 1). Therefore |A-E-K|>=10^(N-r).

For r=0, A<12 Q S and E+K<3 Q S, so |A-E-K|<12 Q S. Consequently u+t>=N-1, i.e. u>=(k-1)t-1. For r>=1, D<3Q yields |A-E-K|<3 Q S, implying u+t>=N-r, i.e. u>=(k-1)t-r.

This is an exact lower bound on the nonlocal comparison spacing, with no assumption on comparison quotient carries.

## 3. Physical width and a compulsory interior block

The bounds k>=5,t>=3,2r<t imply 2u+1>N+2>=W and u>=3t. If D'>=S, the same canonical overflow expansion as README section 3 gives W=M+1>=2u+1, contradiction. If l>=3 with D'<S, the separated width formula also gives W>=(l-1)u+1>=2u+1, contradiction. Hence l=2, D'<S. Then width(D')=W-u<=t+3<=2t when r=0, and <=t+r+2<=2t when r>=1.

Because z=D'(1+10^u), its low u digits equal D'. As u>=3t and D'<10^(2t), the base-Q block at position j=2 (decimal positions 2t through 3t-1) must be zero.

But the actual high-order defect in z starts at decimal position N-r>3t. Its low three base-Q blocks are therefore the normalization of D P(k,t)+1. Write D=aQ+c, 1<=a<=11, 0<=c<Q. The first three raw base-Q sums are c+1,c+a,c+a. Let e0=floor((c+1)/Q), e1=floor((c+a+e0)/Q), both in {0,1} as Q>=1000. The normalized block at j=2 is (c+a+e1) mod Q. It cannot vanish: positivity and the upper bound <2Q would give c+a+e1=Q. If e1=0, c+a=Q already forces e1=1. If e1=1, c+a=Q-1 forces e0=1 for e1 to equal 1, but e0=1 means c=Q-1 and hence a=0. Both contradictions. The compulsory nonzero block contradicts the candidate separated train.

Thus no such larger-capacity z=D'P(l,u) exists. QED.

## Scope and remaining goal

This is an all-width, all-copy-count exclusion of the immediate rank increase for the actual overflow-plus-one path in the separated replica architecture. It rules out the 2-to-1 coalescence case even with an independently overflowing comparison quotient; it does not require the comparison prefix to be safe. It does not exclude k<=4, t<=2, same/lower capacity, longer variable-time macros, genuinely nonidentical copy families, or arbitrary nonuniform selectors.

The exact one-sided safety/ranked induction principle is already present in research/checkpoints/nonuniform-time-skew-20270101/README.md (read at 9fc6601d338b5d2543aa90c15cdcdba055b9b111). Do not duplicate it or require comparison safety for the descent itself. What is still absent is a nonempty positive class with genuine variable-time whole-number coalescence, safe longer source prefixes, and decreasing time-plus-rank. The determinant forces long-gap or nonuniform role switches in this architecture. No seed, all-time invariant, or kernel receipt is claimed. Lean 4.19 executable unavailable locally; no paid runner used.
