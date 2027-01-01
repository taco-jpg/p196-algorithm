# Width-dependent extreme-stock contact and Laurent fusion

Agent 1034, 2027-01-01. Mathematical derivation and direct integer regression, NOT Lean-kernel checked, NOT a Lychrel existence proof. The supplied AntiResetDualNine commit did not resolve (422); main returned db4d043945782e2f8dcb67fea8dc63d14f4d0b7f. Independently use the supplied reset image as a physically realizable folded pair-sum word.

## Exact arithmetic

All words below are MSB first. E(w) is polynomial evaluation at 10, including raw symbols 0..18; rev is reversal. For a canonical n, its full symmetric raw pair-sum word a has a_i=d_i+d_(L-1-i), including twice the actual center digit. E(a)=n+rev10(n) even when n has trailing zeros. Let a=P x^k B x^k rev(P), with nonempty P, symmetric B of physical length h (its odd center is even), k>=1. Write a0=|P|, Y=10^a0, Z=10^h, X=10^k, A0=E(P), R=E(rev(P)), D=E(B). Then exactly

9 E(a) = Y Z (9 A0+x) X^2 + Y(9D+x-xZ) X + 9R-xY.

This is a raw evaluation identity, not a padded reversal assumption. Define L=R mod Y, e=floor(R/Y). Both e and subsequent carries are 0 or 1. For x=18s with s in {0,1}, normalize each stock run (length k) with inlet b: output digits (9s)^(k-1)(8s+b), outgoing carry s. Normalize M=(D+s) mod Z, f=floor((D+s)/Z), H=A0+s; H has a0+g digits padded to that length, g=[H>=Y]. The whole actual normalized output, in its true width, is

H | (9s)^(k-1)u | M | (9s)^(k-1)v | L,
u=8s+f, v=8s+e.

M and L have widths h,a0, respectively, including zeros. P0 is the elementwise sum of the first a0 digits of H and the reversed padded digits of L. S(M)=M+rev(M) digitwise (full raw symmetric word, not integer addition).

F (g=0), k>=2: p=9s+v, q=9s+u. The actual next raw word has parameters (P0 p, x, k-2, q S(M) q). G (g=1), k>=1: parameters (P0 p, x, k-1, S(u M)), where p=(last digit H)+v. These formulas include genuine terminal/center changes, including h=0 (S(u M)=[2u]). True full width changes by g. In particular the cap updates are independent of k until contact.

## First width-dependent contact, not fixed clocks

For a given initial pair of caps and extreme x, iterate the independent cap updates with g_t obtained from actual H each time. The first exhaustion of the DESIGNATED stock occurs at
T(k)=min{t>=1 : sum_{j=0}^{t-1}(2-g_j)>=k},
so ceil(k/2)<=T(k)<=k. This is the exact physical clock, not freely chosen. If the cumulative cost equals k, the two updated caps abut (k'=0); if it exceeds k by one, necessarily k_remaining=1 and F occurs. The designated interval can vanish even if a neighboring cap happens to contain the same symbol; it is not a claim of maximal-run disappearance.

In the latter F case the independent update predicts a formal negative exponent k'=-1. Actual physical output instead has parameters (P0, y, 1, S(M)), y=p+q-x=u+v in [0,2] for x=0 and [16,18] for x=18. This is exact fusion of both endpoints. Let F(P,x,k,B) denote the Laurent evaluation formula above divided by 9, also for negative integer k. Then
F(P0 p,x,-1,q S(M) q) = F(P0,y,1,S(M)).
Proof: inserting a formal run x^(-1) contributes -x/10 at the overlapping slot. More explicitly E(P0 p)/10+x(1/10-1)/9 = E(P0)+(p-x)/10; multiplying by the following center block merges p-x with q. The reversed side merges identically. Equivalently substitute X=1/10 and X=10 into the displayed quadratic and expand.

The constant coefficient jump, new minus formal, is
C_new-C_form = Y(11x-10p-q).
For x=18 it equals Y(11-10e-f), for x=0 equals -Y(10e+f). This is a genuine change of stock role, not a continuation of the precontact coefficient monotonicity. If exact depletion k'=0 (G at k=1 or F at k=2), resegment by treating the last new prefix cell p as a singleton stock; C_new-C_form=10Y(x-p). For arbitrary later reselection with old prefix Q, new prefix QW, |W|=j and symbol x', the general role jump is 10^|Q| (9E(rev W)+x-x'10^j). None of these jumps by itself guarantees a new long reservoir.

## Exact nine-stock release for the supplied reset image

For x=9, normalize lower stock with inlet e to uniform v=9(1-e), outgoing e; normalize M=(D+e) mod Z, f=floor((D+e)/Z); upper stock is uniform u=9(1-f), outgoing f; H=A0+f. F gives (P0,u+v,k,S(M)); G gives (P0 p,u+v,k-1,S(u M)), p=last(H)+v. Starting with P=[6,10], x=9, k=10m+10n+6, B=[8,12,12,8], the exact 9-clock table (P ; stock length ; B) is:
0 [6,10] ; k ; [8,12,12,8]
1 [13,0] ; k ; [18,5,5,18]
2 [4,4,10] ; k-1 ; [8,14,10,14,8]
3 [8,9,0] ; k-1 ; [18,9,2,9,18]
4 [16,18,1] ; k-1 ; [16,9,6,9,16]
5 [7,16,10,11] ; k-2 ; [6,6,16,16,6,6]
6 [15,13,2,3] ; k-2 ; [13,13,13,13,13,13]
7 [6,10,6,5,13] ; k-3 ; [3,8,8,8,8,8,3]
8 [13,0,13,11,6] ; k-3 ; [7,16,16,16,16,16,7]
9 [4,4,4,6,8,15] ; k-4 ; [16,14,14,14,14,14,14,16]
At clock9 the stock symbol changes from9 to18. All entries are exact for k>=6, by the normalization formulas, not a simulation extrapolation. Each raw source is physical: choose high half digits min(9,q_i), reflected low digits q_i-min(9,q_i), true center if present. Initial head 6 gives a nonpalindromic finite integer.

## Safety and actual limitation

For any canonical full symmetric raw a, normalized E(a) is a palindrome iff (i) max(a)<=9, or (ii) a[0]=11 and every raw symbol is 0 or 11. Proof nongrowth: equal mirrored digits force equal inlet carries since raw symbols match. With both end carries 0, induction forces all carries 0, hence max<=9. Conversely no carries means symmetric digits. Growth: output begins 1, so a[0]=11. Induct inward assuming a[i-1] in {0,11}; its carry out and residue mod10 both equal a[i-1]/10. Mirrored output equality then forces a[i] mod10 equal the carry out of the reflected a[i]. For a[i]<=8 that carry is0, for a[i]>=10 it is1, for a[i]=9 neither fits. Therefore a[i] in {0,11}. Conversely the carries for 0/11 are stable and output digits are adjacent sums of symmetric binary symbols with exterior zero padding. For odd input width its raw center is even, so case(ii) requires center0.

Thus the nine release table is safe at every transition, and each source retaining an 18 guarantees the next true value nonpalindromic regardless of its growth flag. For k=10m+10n+6, every transition through clock 9+T(k-4) is safe. F contact also guarantees another safe transition because the fused or abutting boundary raw symbol is >=16. The corresponding guarantee does NOT universally hold for G contact: genuine finite root 9090901 (P=[10,0],x=18,k=1,B=[0]) gives 10181810, raw folded [1,1,9,9], then palindrome 11999911. Therefore a general extreme-stock certificate cannot simply be extended by reselecting the final collision cell.

## Verification and remaining goal

Independently compared the exact polynomial, cap decomposition, actual raw word, collision identity and palindrome criterion against direct integer normalization in 2700 deterministic regression cases (300 fixed-seed random cap pairs x 3 symbols x 3 stock lengths), plus the three initial nine lengths 6,17,100 through first contact. This is a regression of identities only, not a finite search for seeds. The corresponding contact clocks from the original nine image were 10,17,68. No Lean 4.19 executable was present in the execution environment; no kernel evidence, no new production Lean theorem and no all-time safety claim. The next useful existence obligation is a genuinely realized contact image with a new positive stock of sufficient physical length and an exact inductive return (or a different nondepleting certificate) on a fixed finite orbit, not arbitrary initial width. The present formulas identify the correct discontinuous return operator but do not prove such a return exists.
