# One-column plus-lift: actual larger minus-rank birth and binary quotient99

Let t>=2, t<lambda<=2t, X=10^t, Y=10^lambda, Q=X^2, R=YX, P=RQ=YX^3, d=lambda+2t, M=YX^2-1. Set p=lambda+3t, a=lambda+t, q=2t. Define
n0=(R-1)(Q+1), n=n0+10^(p-lambda)-10^lambda=P-1+(X-1)(Y+Q),
D=(P+1)n.
Then the following are literal decimal identities:
f(n)=f(n0)=11(P-Q);
F=f(D)=11Q M(YQ-X+1);
T=f(F)=11M[(Q+9)(YQ+1)-X^3-9YX].
D,F,T are nonpalindromic, their true widths are 2p+1,2p+2,2p+2 respectively, and M does NOT divide D but does divide F and T. Thus one true growing clock creates the factor 10^d-1, of exponent d=a+t>a. This is not a canonical K component at rank d, and does not assert the multiplication (P+1) preserves the component of n.

## Exact physical proof
n0 has high block Q (q+1 digits) and low R-Q-1 (a digits). Here a>=q+1. Actual reversal is 10^(q+1)(R-1)-R+1, giving f(n0)=11(P-Q). Its first digit is1 and last9. The high digit at position p-lambda is0, the low reflected digit at lambda is9 if lambda<q, or8 if lambda=q. The two exact digit transfers make n no-borrow/no-carry, preserve outer width and every reflected pair sum, hence preserve f. They terminate its trailing-nine run at exactly lambda. Writing n=P+B gives 0<=B<B+1<P. Then D=P^2+(B+1)P+B has actual width2p+1. In adding1 to B, carry-out ones are exactly positions0,...,lambda-1. The padded p-digit reversal changes by 10^(p-1)-99 sum_(i=0)^(lambda-1)10^(p-2-i); multiplying by10 and subtracting P gives the overlap correction -11(P-P/10^lambda). Thus f(D)=(P+1)f(n)-11(P-P/Y)=11(P^2-PQ+X^3-Q)=11Q M(YQ-X+1).

The same F is the separated sum
11(10^a-1)10^(a+2q)+11(X-1)Q.
For s>=2 the literal 11(10^s-1)=10 9^(s-2) 89, width s+2, reverses to 9 times itself. The two blocks are disjoint here, as are their reflected blocks. True width of F is2p+2, so rev(F)=99(10^a-1)+99(X-1)10^(2d-t). Addition and exact factoring give the displayed T. D and n have unequal leading/units (1,9). F ends zero. T has first two decimal digits11 and final two01: all its nonconstant monomials divisible100 and the leading 11 P^2 dominates the lower terms (t>=2). This verifies true nonpalindromicity and widths, not virtual padding.

Modulo M, P is X, YQ is1, and D is congruent to (X^2-1)(1+Y+Q), hence to X^4-Y and then to 10^(2t-lambda)-10^lambda. The last difference is nonzero with magnitude<M since lambda>t and lambda<=2t. So M does not divide D. In contrast F and T have explicit M factors.

## Actual binary and ternary roles
F=99 E exactly, with E=10^(2t)[U_t+10^(d+t)U_(d-t)], where U_j=(10^j-1)/9. Its digits are 1^(d-t) 0^d 1^t 0^(2t), no padding. The two long 1-runs are separated, and both blocks reverse by the same reverse9 identity above.
If t even and lambda odd, D/99 is the literal pal ternary
R_p(100)+(P+1)(10^lambda+10^(2t))R_(t/2)(100), where R_j(b)=sum_(i=0)^(j-1)b^i.
The baseline is alternating 1,0 palindrome. Two low pulses have opposite parity, are disjoint in support, and their mirror pulses are at the upper positions. Thus all digits 0,1,2 and true palindrome. The t-even guard is sufficient only. Also for lambda=2t-1 and arbitrary t>=2, D/99=R_p(100)+(P+1)10^(2t-1)U_t, the analogous two mirrored pulses, literal pal ternary.

This is a finite exact connection pal-ternary quotient99 -> asymmetric binary quotient99, not a return macro. No shared safe component from the original n/K to D is claimed: the plus lift is at overlap, and the carry correction is essential. All calculations use actual decimal reversal. The accompanying checker verifies the formulas, dimensions, rank birth, quotient masks and safety for all tested admissible pairs.
