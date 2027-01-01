# Exact nonuniform PAL0 plus-factor birth of uniform9 center18 (GFGF)

This is a safe all-parameter finite plus→minus bridge, not yet a recursive modulus proof.

Let (k\ge0,m=20k+14,Q=10^{m+1},X=10^{10k},W=10^{10}-1).
The source is (n_0=(Q+1)A_0), with actual cap digit word
[
A_0=6003097000^k\,60030005169969\,0299939969^k
]
where a 10-digit block with exponent k is repeated, not raised numerically. Its ordinary cap folded q is
([15,6,9,12,3,18,16,9,2,0]^k[15,6,9,12,6,1,5]).
Full source odd raw word is the palindromic concatenation of this folded cap q and its reverse, center0. Since m even, Q+1 divisible11 (mature-compatible).

The exact ordinary cap trajectories, with prefix|repeated block|center|repeated block|suffix decomposition, are
0. empty | 6003097000 | 60030005169969 | 0299939969 | empty
1. empty | 1570249692 | 157026155172975 | 0307842975 | empty
2. empty | 7362736722 | 736297706793726 | 3277263726 | empty
3. 1 | 3636364446 | 36369531458636 | 3555363636 | 3.

Each row has repeats k. For a tuple (p,x,c,y,s), interpret digits as integers preserving block lengths:
[
W A(X)= a_2 X^2+a_1X+a_0,
]
(a_2=10^{|c|+|s|}(Wp+x)),
(a_1=-10^{|c|+|s|}x+10^{|s|}(Wc+y)),
(a_0=Ws-10^{|s|}y).
Reversal is the reversed tuple with each word reversed. Direct coefficient addition (W A_t+W R(A_t)=W A_{t+1}) for t0..2 is checked exactly in the supplied replay, and is an identity in X. Thus true cap GFG (widths m,m+1,m+1,m+2), no sample extrapolation needed. A0,A1,A2<Q, so original factor (n_t=(Q+1)A_t) for t0..3 by the disjoint duplicated-block identity. The first three cap words are nonpalindromic by unequal endpoint digits; hence corresponding full factors safe. At t3 first overlap, full literal leading1,last3, nonpal.

Write (A_3=1|H|3), where
(H=3636364446^k\,36369531458636\,3555363636^k), length m.
Full (n_3=1|(E+1)|E), (E=10H+3). No carry beyond LSD in E+1; full raw ordinary prefix is ([4]) followed by the palindromic mirrored sums of H, true center digit4 (doubled8).
The repeated 10-digit blocks of H are paired complementarily, giving 9^(10k) on each end of the tail. The central block has mirrored sums
[
9,9,9,14,14,9,4,4,9,14,14,9,9,9.
]

True head F outgoing carry0; tail cut enters (low0,high1). Each 9 run keeps its opposite carry. Pair 14,14 takes (0,1) through (1,1) to (1,0) and emits 9,9. Pair 4,4 takes (1,0) through (0,0) to (0,1) and emits 9,9. Thus tail ends (1,0) after its three markers and all 9 fields emit9. The actual head emits 2·4+1=9; true center raw8 with incoming low1 emits digit9, doubled18, and high outgoing0. Therefore fourth original literal clock is F and reaches exactly folded (9^{m+1}), c18. Its ordinary q odd ensures actual terminal nonpal. Real widths (2m+1,2m+2,2m+2,2m+3,2m+3). The final target is the uniform-nine minus-factor precursor class, but no path returning to this nonuniform plus source at larger m has been proved.

Direct replay k0..50: 204 actual nonpal transitions and all coefficient identities. Earlier exact finite inverse grammar for cap target uniform-F-preimage tail found two G F^j G branches (j1:296 states742 edges; j2:730 states1946 edges), both allow arbitrary pumped words. This note proves one explicit j1 pump without relying on numerical graph enumeration.
