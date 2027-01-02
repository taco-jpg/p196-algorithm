# Forward nonuniform stock lift through an exact borrow run (2027-01-01)

**Status:** exact all-parameter arithmetic identities, not an all-time recurrence or a proof of existence. Distinct from the centered18 inverse scan. No Lean compilation claimed.

Write R for ordinary decimal reversal, R_w for reversal of a zero-padded width-w word. Let Y=10^q and U=10^d, with q>=3, 1<=d<q. Define L(p,q)=11*10^p*(10^q-1).

## 1. Arbitrary two-chamber forward formula, including mixed-sign correction

Let C=aY+c+1 with a a positive d-digit integer, a<=c<Y, and N=C(Y-1). Write c=Uv+u, 0<=u<U, 0<=v<10^(q-d). Its exact literal high and low chambers are
N=(aY+c-a)Y+(Y-1-c).
The high chamber has q+d digits, the low chamber is padded to q digits; the entire source has 2q+d digits. Thus
R(N)=10^(q+d)(Y-1-R_q(c))+U R_q(c-a)+R_d(a).
Write b_j in {0,1} for the borrow entering digit j when subtracting a from c, both padded to q digits. b_0=b_q=0. Reversing the digit subtraction identity yields
R_q(c-a)=R_q(c)-10^(q-d)R_d(a)+99 sum_{j=1}^{q-1} b_j 10^(q-1-j).
Consequently, exactly
N+R(N)=(Y-1)C_eff +99 U B,
B=sum_{j=1}^{q-1} b_j 10^(q-1-j),
C_eff=C+U(Y-R_q(c))-R_d(a)
      =(a+U-R_d(u))Y + U(v-R_{q-d}(v)) + u+1-R_d(a).
This is a signed, physically normalized chamber formula; no assumed center or padded leading width of N.

## 2. Actual forward rank migration from arbitrary palindrome stock

Suppose a is a d-digit palindrome and v is a nonzero palindrome in padded width q-d. Set z=v10(v), so v=10^z W, where W is a genuine palindrome of width q-d-2z. Set
C=a(Y+1)+U v,
s=d+z, p=q-z-1.
Then
**N=C(Y-1) -> L(p,q+s)** in exactly one genuine reverse-add growth step.

Proof: c=Uv+a-1, u=a-1. Subtracting a from c gives Uv-1. Since a has nonzero units, there is exactly one borrow run b_1=...=b_s=1 and all other b_j=0. Hence B=10^(q-s-1)(10^s-1)/9. The effective coefficient simplifies because R_d(a)=a, R_d(a-1)=a-10^(d-1), and R_{q-d}(v)=v:
C_eff=11*10^(d-1)Y.
The correction is 99 U B=11*10^p(10^s-1). Since p+s=q+d-1, combine terms to obtain
(Y-1)*11*10^(p+s)+11*10^p(10^s-1)=11*10^p(10^(q+s)-1).
The actual source width is 2q+d. The target width is p+q+s+2=2q+d+1 (leading 10). The target ends in zero (p>=1) and so is nonpalindromic. The source is also nonpalindromic: otherwise its successor 2N would be divisible by Y-1; the displayed target is not. Indeed 1<=s<q and (10^q-1)/gcd(10^q-1,10^s-1) >= 10^ceil(q/2)>11, while powers of ten are coprime to Y-1.

New slack q+s-p=d+2z+1. The interior W is arbitrary, and z is independently variable subject only to its physical padded width. For the specific lifted family in the prompt one may choose d odd and q-z-1 divisible by 6; no such restriction is needed for the exact identity itself.

## 3. Necessary contiguous-borrow condition for a direct forward lift

In the chamber setting of section 1, suppose the actual successor equals L(P,q+s), 1<=s<q. Reducing the exact formula modulo Y-1, dividing by 99 using the modulus (Y-1)/9 and cancelling the remaining factor 11 *before* division by 9 requires care: one cannot cancel 11 modulo a modulus sharing 11. The unconditional congruence is
11[9 U B - 10^P(10^s-1)] = 0 mod (Y-1).
Equivalently, with M=(Y-1)/9,
11[U B - 10^P (10^s-1)/9] = 0 mod M.
When q is odd, gcd(11,M)=1, so B must be exactly the q-digit cyclic rotation of a contiguous s-ones block by P-d (mod q), with no leading 1 because B has at most q-1 digits. For even q an additional modulus-11 ambiguity must be retained; do NOT claim unconditional uniqueness.
For the explicit family above the required contiguous run is verified directly for both parities.

## 4. A genuine F,G predecessor with independent signed payload

Let q-2-2z=ell>=4, M=55*10^(ell-2). Choose any ell-digit padded palindrome H whose digitwise addition to M has no carry. Put v=10^z(M+H), D=10^z(M-55). Then R_{q-2}(v)=10^z(55+H) and v-R_{q-2}(v)=D. The padded D is a palindrome because M-55 has word 54 [9 repeated ell-4] 45.
Choose C=50Y+100v+60, so a=50, d=2, u=59. The subtraction c-a is digitwise borrow-free. R_2(50)=5, R_2(59)=95, so C_eff=55Y+100D+55. The exact physical chain is
(Y-1)(50Y+100v+60)
  -> (Y-1)(55Y+100D+55)
  -> 11*10^(q-z-1)(10^(q+2+z)-1).
Widths: 2q+2, 2q+2, 2q+3. First source safe since its successor is strictly less than twice the source (55Y+100D+55<56Y<100Y<=2C); middle and target safe by section 2. Arbitrary symmetric stock H vanishes through the signed difference while the new rank increases by 2+z.

## 5. First-contact obstruction for return from the lifted family

For 2<=C<=Y, A=C-1, w=digits(A)<=q, the exact scalar map is
C -> C+10^w-R_w(A), N=C(Y-1).
In particular it remains at the same old rank until C exceeds Y. At the first crossing, the prior A has q digits (otherwise the next C<=2*10^(q-1)<Y); the new C is
Y+1+A-R_q(A), strictly less than 2Y.
If this new C were a palindrome with nonzero interior, it would have the form Y+1+10v, with nonzero v pal in padded width q-1. Write z=v10(v). Then A-R_q(A)=10v is divisible by 10^(z+1). In its signed digit-difference expansion, each digit lies in [-9,9]; divisibility by 10^(z+1) forces the lowest z+1 coefficients to vanish, successively, by reduction modulo ten. By antisymmetry the highest z+1 coefficients also vanish. Its magnitude is therefore <10^(q-z-1). But 10v>=10^(q-z-1) by padded palindromicity, contradiction. The only remaining palindrome is Y+1, whose N=(Y+1)(Y-1)=Y^2-1 is already a palindrome. Thus the first crossing cannot produce a safe palindrome-coefficient migration source. This does not rule out later contacts or a different rank representation.

## 6. Remaining global obligation

A single finite lifted seed must actually reach a later source in section 2 or 4 (or a genuinely recurrent alternative), with every intervening clock safe and an inductively closed successor domain. The arbitrary stock H or W cannot be chosen again after an actual orbit has started. This is not yet proved. Neither finite rank growth nor many-to-one coalescence by itself is recursive closure.

Literal validation: 9 deliberately selected nonuniform one-step witnesses and 5 two-step witnesses, including large independent zero margins, all passed exact integer reversal, physical width, and nonpal checks. These are regression tests, not evidence of all-time safety.
