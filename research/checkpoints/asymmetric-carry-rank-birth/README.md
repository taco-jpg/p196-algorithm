# Asymmetric carry rank birth

A new exact original decimal reverse-add identity gives a **factor-rank increase by arbitrary j but physical width only +1**. It also gives a genuine same-component relation to a canonical two-minus product. This is not a recurrent component or an existence proof.

## Parameters and statement

Let j,r>=1, e=2jr, m>=e, L=10^j, R=10^e, P=10^m, g=m-e, U=10^g. Put

- k=(R-1)/(L+1) (integer because e is a multiple of 2j);
- a=Lk, b=a+1, u=a-1;
- eps=11R/(10L) (integer), z=2k-eps>0.

For 1<=d<=U with d-1 a literal palindrome padded to exactly g digits (including g=0), define
    n=(P-1)(aP+b-dR).

Then the actual original step is
    f(n)=(LP-1)(2kP-z).

The true decimal widths are 2m+e and 2m+e+1, respectively, and n and f(n) are nonpalindromic. At d=1 the original source is literally
    n=k(P-1)(LP-1),
so every allowed d belongs to the same safe component as this *scaled* canonical product. This is an actual common-next edge, not an inference from multiplication preserving dynamics. In particular j=2,r=1 gives 99 K(m+2,m).

## Proof by physical block decomposition

Write values of blocks in low-to-high order. The source number is literally the five-block word
    [(e,k),(g,d-1),(e,1),(g,U-d),(e,u)].
This follows by expanding the polynomial using a+k+1=R and P=RU. All blocks fit, the top u has e digits, and the total width is 2m+e. Zero-length gap blocks when g=0 have value0.

Write R_l for reversal padded to l decimal digits. The cap a is the repeated high-to-low block 9^j0^j, r times. Consequently R_e(a)=k and R_e(k)=a. Subtracting one from a borrows through exactly its final j zeros: the last 9^j0^j becomes 9^(j-1)8 9^j. Reversing this block shows
    R_e(u) = R+k-eps.
Since R_g(d-1)=d-1 and R_g(U-d)=U-d by decimal complement, reversal of the source word is exact:
    f(n)-n = R_e(u) + R(U-d) + P(R/10)
                    + RP(d-1)+P^2 a.
Here R_e(1)=R/10 and the high block of the reversal is a. Addition and cancellation give
    f(n) = 2a P^2 + (2-9R/10)P + z.
Now (L+1)k=R-1 and L eps=11R/10 give exactly
    (LP-1)(2kP-z)=2aP^2+(2-9R/10)P+z.

The target normalized blocks are [(m,z),(m,P-(9R/10-2)),(e+1,2a-1)]. We have 0<z<R, 0<9R/10-2<R<=P, and R<=2a-1<2R, so this is the actual carry-normalized word of the stated width. The source top u and reversed top a differ by 1, excluding a palindrome. The target starts1 and ends8, except j=r=1 when it ends7, excluding a palindrome as well.

## Exactly one structural reblock after j=2

For j=2, write P=T^2 if m is even (the identities below hold for any m), S=100P, R1=R/1000, new cap a1=(2k+2)/100, U1=S/R1, d1=U1/50+9. The first image is also literally
    (S-1)(a1 S+a1-d1 R1).
This uses 101*(2k)=2R-2 and (11R/1000)-2k=a1-9R1. The cap shrinks to e-3 digits; it is not another input of the same rank-birth law. Set X=a1-1+R1-R_(e-3)(a1-1), R2=10R1, U2=S/R2. One genuine additional reverse-add step is
    (S-1)((X+1)S+(X+1+R1)-(.22 U2-1)R2).
The literal mixed contact switches the outer cap asymmetry from 0 to R1 and regains one cap digit only. The cap still loses two digits relative to the initial e, so iteration without an independent restoring component edge is not justified. No further trajectory or recurrence is claimed.

## Verification

The literal checker tests the five-block word, its actual full reversal, the exact new factor, source/target physical widths and nonpalindromicity over j=1..7,r=1..5,g=0..9 and four pal-payload choices, plus the canonical d=1 equality and j=2 reblock. It is diagnostic only. The adjacent Lean module proves r=1 with **arbitrary j,g,d** against original reverse-add; the general r analytic proof above is separate. No claim that the general analytic r case is already kernel formalized.
