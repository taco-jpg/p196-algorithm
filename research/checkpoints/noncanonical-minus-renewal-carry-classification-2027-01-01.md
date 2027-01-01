# Noncanonical minus-factor renewal: arbitrary-width family and carry-mask reduction (2027-01-01)

Status: exact arithmetic arguments, independently replayed on literal decimal integers; not a Lean kernel certificate and not an existence proof. All reversals below are original whole-number decimal reversal, except explicitly padded blocks. No new branch/PR.

## 1. A genuine noncanonical reset with arbitrary overlap and growth widths

Let Q=10^p, U=10^u, L=10^s, 1<=s<u<p, r=u-s, a=10^r=U/L. Let J be any u-digit palindrome with a nonzero digit at position r (units position 0). Let A be a positive padded palindrome of width p-u with nonzero units digit. Put d=J-a, e=UA+d, D=JQ+e, N=(D+1)(Q-1).

Then the original step is exactly

    N+rev(N) = [(U+L/10)Q/L + 1-U/L]*(LQ-1).

Both the source and target are nonpalindromes. In particular this gives unbounded noncanonical K=U+L/10, M=1-U/L<0, not just the K=11 canonical skip.

Proof: R_u(d)=J-L/10 by the specified nonborrowing single-digit decrement; e-J=U(A-1)+(U-a). In the addition (e-J)+J=e, exactly the carries c_i with r+1<=i<=u are 1: the s leading nines of U-a propagate the carry, and the nonzero units digit of A terminates it. Section 2 gives C_*=(U+L/10)Q+1-a and 99US=11Q(L-1)/10. Expand the asserted product, using M+K/L=11/10.

Source safety: equality of the initial u-digit head J and the reversal of the final u digits would require 2J=U-1+L/10. For s=1 this would mean J=U/2, not a u-digit palindrome; for s>=2 the right side is odd. Target D_1=(C_1-1)=a(Q-1)+Q/10 has residue 1 mod 9. If D_1<Q_1=LQ, Section 3 gives disjoint safety. If D_1>=Q_1, then r>=s, J_1=a/L is a power of ten, e_1=Q/10-a is divisible by U_1=10a/L, and the final u_1 digits are all 9. Thus J_1 is not their reversal.

## 2. Exact general carry-mask theorem (no palindrome/skew assumption)

Let 1<=u<p, J have u digits, J<=e<Q, D=JQ+e, N=(D+1)(Q-1). Write R_w for exactly w-digit padded reversal, including leading zeros. The true decimal blocks of N are J | (e-J) | (Q-1-e), with both lower blocks of width p. Hence

    rev(N) = (Q-1-R_p(e))*QU + U R_p(e-J) + R_u(J).

Let c_i be the ordinary base-10 carries in (e-J)+J=e (c_0=c_p=0), S=sum_{i=1}^{p-1} c_i*10^(p-1-i). Reversing the digit addition equations telescopes to

    R_p(e-J)+R_p(J)-R_p(e)=99S.

With C_*=D+1+U(Q-R_p(e))-R_u(J), this yields

    N+rev(N)=C_*(Q-1)+99US.                 (1)

Same modulus: Q-1 divides the step iff Q-1 divides 99S (U is a unit modulo Q-1). Since 0<=S<=(10^(p-1)-1)/9, gcd(99,Q-1)=9 for odd p and 99 for even p, the only possibilities are S=0, or p even and S=(Q-1)/99. The second is the alternating mask c_1=c_3=...=c_(p-1)=1, all even carries zero. If p>=u+2 it is impossible: the highest required carry would start above the highest nonzero digit of J, with no incoming carry. Thus for such widths same-modulus renewal is exactly digitwise carry-free addition, equivalently digitwise subtraction e-J without borrow.

Larger modulus: for L=10^s, s>=1, (1) implies the exact criterion

    B=(L-1)C_* - 99LUS = k(LQ-1) for some integer k,
    C_new=(C_*-k)/L.

This is necessary and sufficient because gcd(L,LQ-1)=1. It includes accidental common divisors as well as growth resets.

For e=UA+d, 0<=d<U, define delta=A-R_(p-u)(A), K=J+U-R_u(d), M=d+1-R_u(J). Then C_*=KQ+U delta+M. Put Z=99US/Q. If d<J, A>=1 and v=v10(A), T=10^(v+1), d'=d-J+U, then

    Z=R_u(d')+R_u(J)-R_u(d)+1-11/T.

If d>=J, Z=R_u(d-J)+R_u(J)-R_u(d). These follow by reversing the low blocks and the exact borrow through A (R_(p-u)(A-1)-R_(p-u)(A)=(Q/U)(1-11/T)). Thus the necessary and sufficient digit-skew equation is

    (L-1)U delta = [Lk-(L-1)K+LZ]Q - k -(L-1)M.       (2)

There are at most four candidate k per J,d,L: -(11/10)U < k < K+1 <=2U, and k == -(L-1)M mod U. Indeed |U delta+M|<Q, 99US<=11U(Q/10-1), and LQZ is divisible by U (including the borrow case since T<=Q/U). Equation (2) is a bounded choice of arithmetic target for the arbitrary-width reversal skew, not a finite-width catalog.

## 3. Regeneration constraints: disjoint phase, first overlap, multigit ascent

For 1<=D<Q, direct two-block arithmetic gives

    (D+1)(Q-1) -> (D+1+10^len(D)-rev(D))(Q-1).
    D_new=D+10^len(D)-rev(D).

If D==1 mod 9, the disjoint source is safe: palindrome equality would give D+rev(D)=10^len(D)-1, hence 2D==0 mod 9, a contradiction. The update preserves D==1 mod 9. It increases D strictly and D_new<2Q, so the first overlap has J=1 (or e=0, which is immediately the all-nine palindrome Q^2-1). No multigit overlap can be reached directly from a disjoint cap.

When e>=J and the carry mask is zero, the exact cap map is

    D_new=KQ+U delta+M-1.
    J_new=K-b, e_new=U delta+M-1+bQ,
    b=1 iff U delta+M-1<0.

Here |U delta+M-1|<Q (use 1<=R_u(J)<=U-1). For any one-digit J, digitwise no borrow means d>=J, and K=J+10-d<=10. The first ascent to a multigit J therefore must be J_new=10, d=J and delta>=0; the new e is exactly 10 delta. In a safe nondegenerate entry e>=10 requires delta>0. If delta=0 this is a separate e<J boundary regime, not covered by (1). This identifies the mandatory entry seam for a noncanonical regeneration through a disjoint phase. A subsequent carry-free step from J=10, e ending in t0 with 1<=t<=9, has K=110-t, J_new=110-t-b in [100,109], and e_new==10t-1 mod 100. Thus there is a genuine arithmetic multigit ascent route, but no perpetual closure yet.

## 4. Complete one-digit first-overlap growth classification (J=1, p>=2, 1<=e<Q)

For any L=10^s, s>=1, a larger minus modulus divides the next number if and only if:

* d=0, A=e/10>0 is a padded palindrome of width p-1, and L=10^(v10(A)+1). Here the target cap is 11Q/L (canonical).
* or p=3, L=10, d=5, and R_2(A)-A=45. Here the target cap is 555. This is a finite exceptional nonborrow contact.

Proof, borrow case d=0: K=11, M=0, Z=11-11/T. The k bounds sharpen to -3<k<3 and k==0 mod 10, so k=0. Equation (2) becomes

    delta=(11/10)*Q*(T-L)/(T*(L-1)).

If T<L and L>=100T, its negative magnitude is >Q/T, impossible because R_(p-1)(A)<Q/T. If L=10T, integrality forces L-1 | 99 (remove powers of 10), so L=100, T=10, giving delta=-Q/T, also impossible.

If T>L, write t=log10(T), s=log10(L), w=p-t+s-1. The integer delta has exactly w trailing zeroes, since its coefficient 11*(10^(t-s)-1)/(L-1) is an integer ending in 1. If w>=t-1, both A and its padded reversal have t-1 trailing zeroes, implying A<Q/T, whereas delta>Q/T. If w<t-1, the reversal has at least w trailing zeroes, so A<Q/10^(w+1)=10^(t-s)<=10^(t-1), contradicting its valuation. Therefore T=L and delta=0, with the stated cap. Sufficiency follows from (1).

Nonborrow d>=1: K=11-d, M=d, Z=0, 0<k<12-d, k==d mod 10, forcing k=d<=5. Equation (2) and |delta|<Q/10 rule out d<=4, leaving

    delta=-Q/10+(Q-L)/(2(L-1)).

Necessarily p>s and s divides p (integrality implies L-1 | Q-1). If s>=2, the negative skew B=-delta is divisible by 10, so the end digits of A coincide; their cancellation bounds B<Q/100, but the displayed formula gives B>Q/100. If s=1, B=(4*10^w+5)/9 with w=p-1. The outer digit difference must be +5 (sign, residue modulo 10). Removing those digits gives a negative repdigit 5 target at width w-2. If there are at least two more digits, their outer difference is -5; removing them leaves target (-5*10^(w-4)-4)/9. At width zero or one it is nonzero and impossible; at width >=2 the endpoint difference must be -4 or +6 mod 10, neither can produce a negative skew of magnitude greater than 5*10^(w-4)/9 (the interior contributes less than 10^(w-5)). Width one initially or after the first removal is likewise impossible. Thus only w=2 survives, with endpoint difference +5. Direct substitution gives C_new=555.

## 5. What fails to close in the new family

For Section 1, if r>=s, the target is itself an overlap at Q_1=LQ, with J_1=a/L, e_1=Q/10-a. Its subtraction carries are exactly r-s+1,...,r. Applying (1) gives

    L*(N_1+rev(N_1)) == 11(L-1) mod (Q_1-1).

Since 0<11(L-1)<Q_1-1, the target cannot retain its modulus at the next clock. This does not exclude a different larger factor. Any consecutive direct reset of the #964 bounded-coefficient form has strictly decreasing overlap width: K<2U and |M-1|<=U imply J_new=floor(K/L^2+(M-1)/(LQ))<10^(u-2s+1) if u>=2s, or J_new=0 otherwise. Hence u_new<=u-2s+1 whenever still overlapping; uninterrupted noncanonical resets of this form cannot be perpetual.

The complementary regime r<s enters a disjoint phase, then J=1. Section 4 excludes a direct noncanonical borrow reset there; the regenerative problem is now to sustain the exact carry-free ascent of Section 3 and then solve (2) at a multigit contact. The concrete r=s-1 family, targeted literal replay for r=1..12 with p=3u+10, passes overlap (J,d)=(1,9),(1,8),(2,7),(4,5),(8,1) and loses the current factor at the next clock; no broader claim about that orbit is made. Not an all-time seed.

## Independent checks and limits

Python big-integer actual reversal: 755 instances of Section 1 with u=2..21, all s<u, four p choices and random digit-compatible palindromes; 2,000 arbitrary overlap cases checking (1), the same-modulus characterization, the larger-modulus divisibility equivalence and cap quotient for five s choices each; exhaustive J=1 contacts for p=2..5 and s=1..min(2p,8)-1; immediate-overlap residue/safety tested over u=2..17, all s with 2s<=u, three p choices. No Lean executable available in this session. These tests supplement the symbolic arguments; they are not a proof of perpetuity or Lean verification.


## 6. Strengthened immediate-overlap exclusion: no equal or larger minus modulus at the next clock

This strengthens Section 5 for r>=s. Put a=10^r, L=10^s, b=Q/(10a)=10^(p-r-1)>=L, P=LQ=10Lab. For D_1=a(Q-1)+Q/10, J_1=a/L, e_1=a(b-1), the exact padded reversals are

    R_(p+s)(e_1)=10L(b-1),
    R_(p+s)(e_1-J_1)=10L(Lb-b/10-1),
    R_(r-s+1)(J_1)=1.

The second identity follows from e_1-J_1=(a/L)(Lb-L-1), whose unpadded middle digits are 9^(n-1)8 9^s for b=10^n. Inserting the reversals in the three-block formula gives, for N_2=N_1+rev(N_1),

    10L N_2 = 11[(10a-9)P^2+(90La+10L-10a-1)P-90La].

Suppose H P-1 divides N_2 for H=10^t, t>=1. Since H and 10L are units modulo HP-1, this is equivalent to HP-1 dividing 11 f(H), where

    f(H)=-90La H(H-1)-(10a+1-10L)H+10a-9 < 0.

Then j=-11f(H)/(HP-1) is a positive integer, necessarily j==1 mod 10. But its exact quotient is constrained by

    |j-99(H-1)/b| < 3/b.

Indeed the numerator of the difference over HP-1 is
11[(10a+1-10L)H-(10a-9)]+99(H-1)/b.
Use 1<=10a+1-10L<10a, 0<10a-9<10a, HP-1>HP/2 and a>=L>=10, b>=10. The upper error is less than 22/(Lb)+198/(bP)<3/b; the lower error exceeds -22/(HLb)>-3/b.

If H<=b/100, j<1. If H=b/10, then b>=100 and 8.88<j<9.9, forcing j=9. If H>=b, M=99H/b is an integer ending in 9 (H=b) or 0 (H>b). For b=10, M-10.2<j<M-9.6 forces j=M-10. For b>=100, M-1.02<j<M forces j=M-1 if integral at all. None has residue 1 mod 10. Contradiction in every case, uniformly in t.

H=1 was ruled out by Section 5. Therefore the r>=s branch of the arbitrary-width family cannot renew to any minus modulus of width at least p+s at the immediately following physical clock. This does not exclude later return after leaving the minus-factor architecture, nor a different reset family. Independently checked the polynomial and quotient bound on 396 parameter tuples (s=1..11, r=s..s+8, four b choices); the proof is all-parameter.
