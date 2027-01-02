# Fixed finite payload across cap-width crossing and adaptive desynchronization

This is a scoped extension of independent-complement-caps.md. It derives exact literal transformations past the first rank-cap crossing, and one genuine adaptive decimal shift at a desynchronization. The subsequent crossed-cap continuation is finite evidence and a guarded arithmetic rule, not an all-time invariant.

## One extra base-B overlap layer

Keep the same shifted-pal binary payload W, indexed from least-significant position, and numeral

    N = D0(B^m−1)+K(B−1)W.

Assume the initial active run has at least three bits, and every run has length at least two. The shifted-pal property gives a final active run of at least two. Keep c=floor(D0/(B−1)), L0=D0−cB+K−1, and require 0≤L0<B. We now allow c<B² and K≤B², with c>0,K>0. Write

    c=fB+g, 0≤f,g<B,
    K=aB+k, 0≤a<B, 1≤k≤B,
    D=K−1, ell=len(c), J=10^ell, D<J.

For a,f both zero this is the earlier depth-zero case. For the extra layer, assume ell>b (B=10^b), so the padded reversals with spacing b can be interpreted literally; this is the actual crossing case.

At low block i0 the digit is B−L0−1 with outgoing borrow1. At i1 the signed coefficient is −c−1=−fB−g−1, so the normalized block is B−g−1 and borrow f+1. At i2 the initial plateau gives block B−f−1, after which the ordinary borrow pattern resumes. For i≥3 the actual interior normalized blocks are

    f_k(w_(i−1),w_i) + a(w_(i−2)−w_(i−1)),
    f_k(x,y)=(k−1)x+(B−k)y.

Indeed the signed borrow state is 2w_(i−1)−w_(i−2) when a=1; for general a it is w_(i−1)−a(w_(i−2)−w_(i−1)). Direct substitution in K(w_(i−1)−w_i) minus this carry gives f_k plus the displayed marker, and the next analogous borrow. No two switches are adjacent. Consequently every nonzero marker is on a plateau, where it is either +a on a zero block, or −a on B−1. Each is within [0,B−1]. The high plateau absorbs the last marker, leaving ordinary outgoing borrow1 at the top. The leading integer is exactly cB+L0. Thus this completely specifies the true decimal width and normalization even after K or c cross B.

## Marker reversal and same exact scalar maps

Put barU=R_b(k−1), barV=R_b(B−k)=B−1−barU. Reversing the plateau marker blocks contributes +R_b(a) on the zero plateau, minus R_b(a) on the high plateau. The fixed i2 marker contributes −R_b(f) at its reversed place. The shifted-palindrome condition gives

    sum_(i=3)^(m−1) (w_(i−2)−w_(i−1)) B^(m−i)
       = −(B−1)W/B²+B^(m−2)−1/B².

Combining with the i2 marker, the extra reversed block polynomial is

    −R_b(a)[(B−1)W+1]/B² + [R_b(a)−R_b(f)] B^(m−2).

Now reverse the base blocks f_k exactly as in the depth-zero lemma, but with the low block next to the outside now B−g−1. Using

    rev_ell(D) = (J/B) R_b(k−1) + (J/B²) R_b(a),
    rev(c) = (J/B) R_b(g) + (J/B²) R_b(f),

all extra high/constant terms cancel in the same manner. The result is EXACTLY the old reverse formula

    rev(N) = Dr(B^m−1) + lambda(B−1)W,
    lambda=J−rev_ell(D),
    Dr=J(B−1−R_b(L0))+J−lambda−rev(c).

Thus the two independent complement caps T=D0+K−1 and D=K−1 still update by

    T' = 10^(b+ell)+T−rev(T),
    D' = J+D−rev_ell(D).

This proof also explains why A+K wrapping in a rank block is not intrinsically a failure. The actual guard for this extra layer is the one explicitly checked above, not a guessed repeated clock.

## Stronger safety for a fixed finite payload

Choose m divisible by3 and number of ones in W not divisible by3. If D≡1 modulo9 then any symmetric same-form reversal identity gives K−lambda≡2 modulo9. Palindromicity would force

    (D0−Dr) S_m(B)+(K−lambda)W=0.

Modulo3 the first term is zero (S_m≡m), the second nonzero. This requires **no magnitude bound on the cap differences K−lambda**.

Use the single fixed finite W with low-to-high bits 111000011, m=9, ones5, and p=4, B=10^8. The actual balanced input V from the preceding verified five-clock family is built with high pair10, low pair01, interior pairs equal11 or00 according to W's interior bits. The checker replays five literal initial steps, then 21 exact independent complement-cap steps (15 using the extra layer). Every row is nonpalindromic. It stops when the integer width of D is one greater than ell, not because of an arbitrary time limit or depleted binary runs. At this actual point:

    T=9115757860000302424891
    D=157414954948624, K=D+1
    N=9115757860000302424891984258504505137500000000000000000000157414954948624990884242139999697575108.

The fixed W has a single interior zero run, so this same number is

    N=(T+1)(10^L−1)−K(10^u−10^v),
    L=72,u=56,v=24.

## Literal desynchronization and one-digit adaptive shift

For general such geometry put b_g=u+v−L, a=len(T), d=len(D), ell_g=a−b_g, g=L−u, s=u−v. When D fits the high/middle blocks and T fits the low block, the literal word is

    T | (10^g−1−D)_g | D_s | (10^v−1−T)_v.

Reversal of this exact word gives the true high/low cap T'=10^a+T−rev(T), and middle coefficient

    K'=K+10^ell_g−10^(ell_g−d) rev(D).

If d>ell_g, this may be fractional but multiplies G=10^u−10^v with a power of ten in both terms. Set j=d−ell_g and move both exponents down by j, with

    K_new=10^j K+10^d−rev(D),    u_new=u−j, v_new=v−j.

This is exact ordinary integer arithmetic at the same output, not a padded reversal of a different number. At the actual t21, j=1 gives T'=17131515829999614849772, K_new=2147300090071499, u_new55,v_new23. The new scalar coefficient is integral. T and K−1 both still have residue1 for the complement defect D (K has residue2). The symmetric ideal-form nonpal proof also survives this geometry shift: after dividing by9, (10^L−1)/9≡L≡0 modulo3, (10^u−10^v)/9≡u−v=32≠0, and the scaled difference of the K and its reflected coefficient is a unit modulo3. At the following clocks the geometry continues without a new shift.

## Actual high/low cap overlap and crossed-cap correction

For possibly unequal high/low caps write

    N=A10^L−C−K(10^u−10^v),
    T=A−1, U=C−1, D=K−1.
    D=d_h 10^g + d_l,  U=u_h 10^v+u_l.

Suppose T−d_h>0 has actual width a (same as T for the following scoped rule), and 0≤D−u_h<10^s. Then the exact ordinary decimal blocks are

    T−d_h | (10^g−1−d_l)_g | (D−u_h)_s | (10^v−1−u_l)_v.

For subtractions T−d_h and D−u_h let W_h,W_l be their reversed borrow-bit weights in widths a,s respectively (pad both inputs and allow formal power-ten scaling if a width differs). The ordinary identity for reversal of a subtraction is R(x−y)=R(x)−R(y)+99W. Substituting in the block reversal cancels the contributions of d_h and u_h from the split pieces of D,U. The exact new (possibly rational before exponent normalization) coefficients are

    A' = A+10^a−R_a^*(U) + 99·10^(a−u) W_l,
    C' = C+10^a−R_a^*(T) − 99 W_h,
    K' = K+10^(a−b_g)−R_(a−b_g)^*(D),

where R_j^*(x)=10^(j−len x)rev(x) denotes literal numeric reversal rescaled to the stated decimal positions. Rational denominators are powers of10; move L or both u,v down to clear them, and upward to absorb common trailing zeros, preserving the numeral exactly. This rule is scoped to the true literal guard above; no assumption of recurring positivity/geometry is made.

If T=U and both subtractions are digitwise borrow-free, W_h=W_l=0 and the symmetric ideal map continues. At t24 of the fixed seed, T overlaps the low boundary by one leading digit 1, and D−1 is digitwise borrow-free; cancellation is therefore exact. At t25 high quotient d_h=2 subtracts borrow-free from T, but low quotient u_h=8 must borrow once from D units7. The actual discrepancy from the ideal symmetric map is exactly +99·10^71. This is the first failure of the symmetric mod3 safety proof. The literal row at that clock is nevertheless nonpalindromic (leading8, units7), and the next is recoded by L→71, A=10(T_ideal'+1)+99, C=T_ideal'+1 (unequal caps), with the same middle positions.

The checker verifies six further literal crossed steps, through the first sign obstruction of the positive-low-cap mode: at t32 its next C' is −796288422291406797874202125. All checked rows N0 through total age37 are nonpalindromic by original decimal replay. The first 25 protected steps after the genuine age5 input and the first mismatch are not a universal continuation theorem; the later finite rows do not prove safety after the symmetry break.

## Replay and scope

The standalone JS checks the original fixed finite seed's full first five clocks, all 21 independent cap steps including 15 extra-layer normalization steps, actual desync and borrow-free overlap, the exact mismatch correction, and the six crossed-cap steps. It stops at the first positive-low-cap sign obstruction. No finite payload is enlarged during replay.

The formal geometry can be shifted, and a crossed low cap may require sign normalization. Neither indefinite geometry renewal nor an invariant forbidding a palindrome after the symmetry break is proved. No Lean proof is claimed.
