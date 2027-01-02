# Nonliteral anti-pal overlap: variable middle payload and first cap contact

**Status:** exact finite original reverse-and-add arithmetic, analytic identities and selected BigInt controls, not Lean-verified and not existence. Complements the [literal opposite-debt overlap](../anti-pal-overlap-opposite-debt/README.md). Here the canonical quotient is NOT a literal palindrome, yet retains the larger minus factor; this gives a whole independent payload family. Its forced first borrowful cap contact is resolved below, no later clocks or rank trials.

## Arbitrary pal middle, actual rank gain

Choose u>=3,k>=1, r=2(u+k), R=10^r, S=10R, and a padded odd-length literal palindromic decimal word C of length 2k-1 (leading zeros allowed). In high-first decimal notation let

    A=1^u C 1 0^u,   N=(R-1)(R+A+1).
    D=1^u 0^(2k) 8^u,   P=(S-1)(D+1).

As integers A is true width r and ends u zeros. The five letters in the formula for A are concatenations, not products. Normalize N as true `1 | (A-1)_(r) | comp_r A`. Its ordinary raw half-word is

    [10]^u 9^(2k) [8] 17^(u-1),  true center18.

Indeed q0=10, ordinary q_i=9-a_i+(A-1)_(r-i); A-1 has u trailing nines, then a zero, and its remaining digits agree with A. The middle chosen pal C (with matching 1 endpoints) makes exactly the 2k q9 ties. Its content disappears in the raw sum. Actual low carry is1 on the entire middle nine corridor, actual reflected high carry there is0, reset by the q8. The G two-clock quotient p_i=q_i-9 E_ref therefore has literal high-first digits

    P=1^u 0^(2k) 8^u 9 8^u 9^(2k) 1^u.

Although not palindromic, P is exactly D|9|comp_r D = (S-1)(D+1). In ordinary semantics the true G clock (N endpoints1/9) emits the high-first digits `1^u 0 9^(2k+1) 8^(u-1) 9 8^(u-2) 7 9 0^(2k) 1^(u-1) 0` for u>=3, so its output endpoints1/0. This is direct normalization of the q word with the physical mixed carry through q9; it is not 10^(2r+1)+P-1 (that special formula applies only to the all-high carry case). For symmetric raw q and its actual G outgoing carries c_j, value(f(N))=value(q) and true reverse(value(f(N)))=10*value(q)-99*sum(c_j*10^(L-j), j=1..L). Hence f^2(N)=11(value(q)-9*sum(c_j*10^(L-j), j=1..L))=11P (actual F, head1), with P digits computed above. N has endpoints1/9 and is nonpalindromic. The old M_r factor is indeed released at this rank gain. If R-1 divided 11P=(10R-1)*11(D+1), then L0=(R-1)/99 would divide D+1 (r is even). With X=10^u, 9(D+1)=R-(10^(2k)-8)X+1; since R≡1 modulo L0, this would require L0 to divide (10^(2k)-8)X-2. That number is positive and less than R/X<=R/1000<L0, impossible. Thus 11P has the genuine literal new factor S-1 and true width 2r+2, while losing old R-1. In particular k=1 gives the rank-gain target differing from the uniform literal Q by -198*10^u*(S-1) after the factor11 (the earlier literal09 branch differs by -99*10^u*(S-1)). This follows by replacing its two inner reflected pairs, whose power gaps are r+1.

## Exact retained scalar cap segment

Let p=r+1=digits(S)-1, m=2k-1, U=11(D+1), H=U-1. The old rank S-1 is disjoint at this point. The standard separated minus-product step for 0<U<=S sends (S-1)U to (S-1)(S+U-R_p(U-1)); thus H evolves by H'=S+H-R_p(H). Actual normalization of 11D+10 gives the first cap below, and ordinary subtraction with carries through the central zero stock gives:

    H0 = 1 2^(u-1) 1 0^m 9 7^(u-1) 8
    H1 = 2 4^(u-1) 2 0^m 8 5^(u-1) 7
    H2 = 4 8^(u-1) 4 0^m 6 1^(u-1) 5
    H3 = 9 7^(u-2) 6 8 0^m 1 2^(u-2) 3 1.

For the first two subtractions the lower negative coefficients borrow through the zero run, stopping just before the high cap. For H2 the high internal 8-vs-1 differences reverse the borrow orientation, giving high 9|7^(u-2)|68 as displayed. Each H0..H3 is smaller than S, has width p, and is 1 modulo 9 (true initially for 11D+10, preserved by the cap map). So no associated disjoint product can be palindrome: that would require H+R_p(H)=S-1, impossible modulo9. The next cap H4=S+E is the first true overlap, where exact anti subtraction gives

    E = 8 4 5^(u-3) 4 6 9^m 2 5 4^(u-3) 5 2.

This follows from high differences 8,4,5^(u-3),4,7 and reflected negatives; the lower borrow turns the zero stock into nines and high boundary7 into6. The actual widths stay 2p for three F clocks and grow to 2p+1 at this fourth G.

## First overlap, still retained, and first true borrowful G

At n4=(S-1)(S+E+1), literal blocks are 1|(E-1)_(p)|comp_p E. Since E ends2, R_p(E-1)=R_p(E)-S/10, and actual addition gives

    n5 = f(n4) = (S-1) U5,
    U5 = 11S + E - 10 R_p(E).

The cap overlap is retained, and this clock is actual F (head1/unit7). Put B=U5-1-9S=2S+E-10R_p(E)-1. The displayed E has first digits844/845 and R_p(E) first digits254/255, so .284S-1<B<.306S. Its final two digits are52, leading digit8, hence B ends71. In particular U5 has leading cap9 and B-9 borrows exactly into its tens6 (71->62). The actual n5 blocks are

    9 | (B-9)_(p) | comp_p B.

Thus n5 lead9/unit8, head17, true next G. Since R_p(B-9)-R_p(B)=9S/100, putting V=10R_p(B)-B, exact physical f gives

    10 f(n5) = 190 S^2 - (10V+171) S + 10V + 80.

This loses the old S-1 factor, since 10 f mod(S-1)=99. A literal factor 10S-1 would require (10S-1)/9 to divide 5V+36: multiply the last equation by ten and reduce using 10S≡1, giving 100 f≡90V+648. The reversed B starts17, so 1.394S<V<1.516S+1. Consequently for p>=9, 5V+36 lies strictly between six and seven times (10S-1)/9. This excludes that next literal rank.

There is no same-folded disjoint minus alias at rank >=p+1 either. The G source n5 real center raw is4 (units of B-9 are2); its last ordinary sum is13 if leading B=2, else12 (leading B=3). These strict high sums give low center inlet1, center digit output5 and high last ordinary output3 or2. The newborn last pair is therefore8 or7 at the actual even width 2p+2. Its head is8 (lead1/unit7 in the numeral). A disjoint alias of rank p+1 with outer cap of length p+1 would require entire outer raw anti symmetry, so last sum10 to complement head8. A greater disjoint rank instead requires centered18. Neither is possible.

All eight actual clocks from N are GFFFFGFG; both overlap F source/target have unequal outer digits, and the last G output begins1, ends7. The disjoint stages are safe as above. This is a finite positive rank edge plus bounded cap relay and its first actual borrowful exit, NOT a repeated rank gain. No further trajectory or higher-rank scan is asserted.
