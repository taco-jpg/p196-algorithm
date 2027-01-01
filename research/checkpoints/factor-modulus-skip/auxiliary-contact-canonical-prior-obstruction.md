# Scoped exclusion of the previous pure auxiliary flat at the verified rank contact

This narrows the positive witness family in auxiliary-skew-rank-contact, not a negative theorem for rank contact in general. Use the exact P53 signed-skew seed and four-nine stock from that checkpoint, D_t=Phi^t(D0), M_i=D_i+1. M10 and M11 have the same decimal width j=113, as does M12. For any p>=116, Q=10^p,w=p+j, suppose a contact source has actual high cap A of width w, lower L=M11(Q-1)-A, separated caps; one-step literal rank+1 reembedding is into a complement-sum Mnew=Dnew+1 with Dnew of same signed skew as D0, and high output cap 100 times the new high cap. The exact necessary contact equation is the one in auxiliary-skew-rank-contact:
    99(A-R_w(A)-W)+1000 Dnew Q-100 Dnew
        =(M12+99M11)(Q-1)-1000Q+100,
where W is reversed true carry tape of A+L=M11(Q-1). All terms are digitwise checked below.

Additional hypothesis here: A has a previous separated, width-w high cap A0, lower L0, with digitwise carry-free A0+L0=T0=M10(Q-1), original F(A0 Q^2+L0)=A Q^2+L. Since R_w(L0)=R_w(T0)-R_w(A0), exact required precursor skew:
    A0-R_w(A0)=A-R_w(T0).
Its paired digits must lie within the corresponding digits of T0 (and leading digit actual nonzero). The auxiliary M step is flat and this uses its prescribed same high-cap width. We do not exclude different prior cap width, different prior M, or nonzero previous carry corrections.

## Exact local prefix automaton

Read actual A digit pairs from both ends. At pair i (low index i, high j=w-1-i), choose low/high digits a,b. Carry state (cl,ch) records addition A+L into the low pair and out of high pair, respectively. Guess high inward carry hn; check ch=floor-threshold(b+hn> T_high), low out cn=(a+cl>T_low). These equations are exact digitwise subtraction T-A. The reversed carry tape digits at these two indices are hn and cl, respectively. Thus signed skew-minus-tape coefficients si=a-b-hn, ti=b-a-cl.

In the contact equation, multiplication by99 is shift2 minus original. Keep last two low/high signed coefficients and auxiliary digits so high checks can be delayed by two positions. Auxiliary digit d at index i ranges over 0..9 with its mirrored digit d+fixed_delta_i in 0..9. For this exclusion we even OMIT the constraint that the later visit to that mirrored index must agree with the earlier choice; allowing more paths can only strengthen emptiness. The signed normalization carries kl,kh suffice in [-4,4] because each equation sums at most two signed coefficients of magnitude10 and one auxiliary digit, with decimal carry relation. Check high extra digits of the right hand side before the main delayed high equations. Require actual high leading A digit nonzero; enforce the low digits of A+R(L) at units (the full divisibility by100 would be another necessary test, not needed for this exclusion).

For precursor add two signed inward carry coordinates pl,ph. If dp=low A0 digit minus mirrored high A0 digit, the normalized exact precursor equation gives
    dp = a - (R(T0))_low - pl + 10 pn,
    phn=10 ph + dp + b - (R(T0))_high,
where pn guessed [-3,3] is next low carry, phn next high inward carry. Require both possible predecessor digits within T0 low/high bounds and actual leading digit nonzero. This is necessary and sufficient locally for the signed skew equation; only a necessary outer prefix is used.

The resulting 12-coordinate finite frontier starts with all carry/buffer coordinates zero. The checker empties at the 64th mirrored pair (zero-based63), without applying any auxiliary mirror-consistency or center test, and without a state cap. These first 64 paired positions use only fixed high and low boundary digits of M11(Q-1), M10(Q-1), and (M12+99M11)(Q-1)-1000Q+100. All are independent of p>=116 because multiplying by Q places the boundary polynomials beyond their fixed prefix/suffix lengths, and the aligned shifts p+3 cancel against the high paired position p+j-1-i. Thus the same exact outer prefix exclusion holds for all p>=116. No deeper pure carry-free layering can repair the absent immediate predecessor.

This does not constrain a previous trajectory that uses an actual carry correction changing the complement-sum phase, or any later/common-future rank promotion outside the stipulated literal contact. No all-time Lychrel claim.
