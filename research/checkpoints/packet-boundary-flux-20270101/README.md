# Packet boundary flux, residue birth and two-phase front exclusion
2027-01-01, Serotine researcher 1131. Paper proof and literal Python diagnostics; NOT Lean-checked, NOT a P196 solution. Independent of the asymmetric decorated-hole ancestor family.

## Original physical model
Let n>0 have canonical decimal digits d_i, least significant first, true length L. Define q_i=d_i+d_{L-1-i}, 0<=i<L, and c_0=0, c_{i+1}=floor((q_i+c_i)/10). Then q is palindromic, c_i in {0,1}, and the ordinary reverse-add gives output digits a_i=q_i+c_i-10c_{i+1} and a_L=c_L if c_L=1. F means c_L=0; G means c_L=1. Put l_i=c_i, h_i=c_{L-i}. The next pair-sum word p is computed from these actual output digits, never from a padded virtual center.

For F, for every 0<=i<L:
    p_i=2q_i+l_i+h_{i+1}-10(l_{i+1}+h_i).
For G, for every 1<=i<L:
    p_i=q_i+q_{i-1}+l_i+h_i-10(l_{i+1}+h_{i-1}).
The endpoints in G are p_0=p_L=1+q_0-10c_1.
All identities are full-word identities, including the true center. A symmetric q word with q_0>0 and even central q when L is odd is physically realizable: choose high-side digit min(q_i,9), low-side digit max(q_i-9,0), and the central digit q_mid/2. The constructed word has true width L (for L=1 use its nonzero central digit).

## 1. Exact alternating boundary-flux law
Use x_i=q_i-9, x'_i=p_i-9. In F define e_i=l_i+h_i-1, including true endpoints. Direct subtraction gives the integer identity
    x'_i - [2x_i+e_i+e_{i+1}] = 11(1-l_{i+1}-h_i).
In G define J_0=J_{L+1}=1 and, for 1<=i<=L,
    J_i=q_{i-1}+l_i+h_{i-1}-10.
For 1<=i<L,
    x'_i - [J_i+J_{i+1}] = 11(1-l_{i+1}-h_{i-1}).
At i=0,L the same congruence x'_i=J_i+J_{i+1} mod 11 follows from the physical endpoint formula. Thus the axis change is included.

Write Q(a,b)=sum_{i=a}^{b-1}(-1)^i x_i mod 11. For arbitrary valid cuts (and the appropriate output width), telescoping gives
    F: Q'(a,b)=2Q(a,b)+(-1)^a e_a-(-1)^b e_b.
    G: Q'(a,b)=(-1)^a J_a-(-1)^b J_b.
This works for any number, mixed masses and lengths of packets, even if their interiors collide. Adjacent intervals add exactly.

### G gap ancestry dichotomy and sharp birth budget
Physical carries imply:
* q_{i-1}<9 -> J_i=q_{i-1}-10 in [-10,-2].
* q_{i-1}>9 -> J_i=q_{i-1}-8 in [2,10].
* q_{i-1}=9 -> J_i=-1,0,1 according to the two outgoing carries.
Hence J_i=0 mod 11 iff q_{i-1}=9 and its outgoing ports are opposite. All J_i are between -10 and 10.

Since 0<=p_i<=18, p_i=9 iff J_i+J_{i+1}=0 mod 11. A consecutive output 9 gap [a,b) in the interior therefore has either:
(I) every ancestral J_a,...,J_b zero: precisely a source opposite-9 run [a-1,b), of one greater length; or
(II) a nonzero alternating ancestral residue, J_{i+1}=-J_i mod 11 across every adjacent pair.
There is no mixture of I and II inside one output 9 run. In II every adjacent ancestral q_{i-1},q_i is different. Indeed, equal non-9 q forces equal J; equal neighboring 9s propagate both carries unchanged, also forcing equal J. Equality and alternation would force J=0 since 2 is invertible mod 11.

For any disjoint interior output type-II gaps, their TOTAL length is at most V(q)=#{i:1<=i<L and q_i!=q_{i-1}}. Each gap cell requires one distinct ancestral transition. This is an exact all-width lower bound on source variation required for regenerative birth of separated nonzero charges; it is not a finite scan.

Between two inherited gaps the output packet has Q'=0 after G, independent of its input mass. Splitting a packet by a new gap creates two compensating charges, and the new gap needs the alternating ancestral variation budget above. Through F an interval bounded by source opposite ports has Q'=2Q, so a nonzero-charge packet cannot be erased into a 9 run between two inherited opposite cuts. Therefore a renewable grammar of persistent nonzero-charge packets separated solely by inherited opposite-9 gaps is impossible, even with arbitrary packet counts, changing axis, and intervening flat clocks. This does not exclude births from type-II stock or neutral packet grammars.

### True center
For G, J_i=J_{L+1-i} by actual reflection. The central ancestral J is never zero: if L is odd, the corresponding source q is the even central 2d; if L is even and the central mirrored pair has q=9, its adjacent carries copy across the true middle and both outgoing carries are equal. Thus the half-row chamber between an inherited gap and the true center has nonzero alternating charge at a growth clock (take cut floor((L+1)/2), excluding the middle cell when output width is odd). This rules out silently replacing the center by an inherited opposite gap. No independent free center is assumed.

## 2. Exact coalescent grammar and mod-3 obstruction
Define at each source cell
    A_i=q_i+h_i-10l_{i+1}, B_i=q_i+l_{i+1}-10h_i.
The G interior is exactly p_i=A_i+B_{i-1}, not just modulo a prime.
For matched outgoing ports l_{i+1}=h_i=b_i, let u_i=q_i-9b_i in [0,9]. Then A_i=B_i=u_i. For opposite-9, (A_i,B_i) is (10,-1) or (-1,10).
Consequently every arbitrary matched-output block is a genuine convolution in G. For u=1,...,8, the two lifts q=u and q=u+9 force their respective matched carries; the interior next pair sums are independent of every such sign choice. The u=0,9 lifts involving q=9 require their actual matched ports. This gives arbitrary independent signed species, not a fixed scalar coefficient. For a whole matched row undergoing G, q_0>=10 (otherwise q_0=9 with c_1=0,c_L=1 would be opposite), and the full next word is
    p=[u_0, u_0+u_1, ..., u_{L-2}+u_{L-1}, u_{L-1}].
An all-matched G row cannot be followed by another G if the next row is also all-matched, since p_0<=9 and p_0=9 with growth forces opposite output ports.

For a whole matched F row, use b_{-1}=b_L=0. Then exactly
    p_i=2u_i+b_{i-1}-2b_i+b_{i+1}.
No approximation or virtual width. The discrete Laplacian is in [-2,2], and is zero modulo 3 iff the three binary bits are equal. Let D(q)={i:q_i not divisible by 3}. Every i incident to a sign-wall in b belongs to D(q) union D(p), since u_i=q_i mod 3. In particular the number of internal sign-wall edges is <= |D(q)|+|D(p)|. This is an all-width residue budget for a variable number of signed species.

If both q and p are entirely multiples of 3 and this flat source is matched, every bit triple is equal. The zero ghosts force b identically 0, hence no carries and the next actual integer is a palindrome (output digits equal symmetric q). An all-time class in which every q is all-matched and every q_i is divisible by 3 is therefore impossible: a flat clock occurs at least once in its first two clocks and is fatal. This excludes a natural multi-species grammar of u in {0,3,6,9}, regardless of packet number, nonuniform gaps, width, cap or endogenous calendar. Pivot: retain sparse nonzero residue species at sign interfaces rather than imposing this congruence globally.

## 3. Exact outward-front obstruction, GF calendar, 3/6 bulk phases
The constant raw q phases 12 and 6 swap on each F or G in the physical interior, so each is stationary under GF (G then F). A transition from raw 12 stock into a packet with first defect x=13 is a protected expanding front. Here 'stock' means a consecutive inherited uniform interval to the left, with at least three preceding cells still in that interval and enough room to compute the F neighbor. No assertion about cap or center beyond the stock is made.

With x in 13,...,18 at index k, the G row is uniform 6 just to the left of k and its cell k is 3+(x-9)=x-6. The F low incoming carry at k is 0. If the G cell k is >=10, or is 9 with reverse incoming carry 1, its reverse outgoing carry is 1, so the first defect after GF occurs at k-1 and equals 13 (the old q=6 site receives one carry); the preceding stock stays 12. Otherwise no shift, and the following exact transition table holds:
    x=13 -> 14 or 15 at k;
    x=14 -> 16 or 17 at k;
    x=15 -> 18 at k, OR a shift with new 13;
    x=16,17,18 -> shift with new 13.
For the x=15 no-shift branch, q^G_k=9 with both incoming carries 0, so p_k=18. These are all possibilities irrespective of the entire packet interior. Starting x=13, within at most three macros the front advances into the stock by one and resets to 13. The other orientation follows by complement q->18-q and complementing both physical interior carries: F and G are complement equivariant in the interior. Thus 6-stock has initiating defect 5. Reflection gives the corresponding right front, with the extra one-site motion of the right coordinate per G due to the changing true length.

For a chamber with two such outward fronts (left or right may use either phase), so long as neither reaches another external boundary and the same GF calendar persists, its span after t macros is at least initial_span+t+2 floor(t/3). Total true width is only initial_width+t. No finite inherited stock can support the chamber indefinitely; internal collisions cannot reverse either front while its stock hypotheses hold. An isolated interface 12|6 in a long uniform region creates both initiating defects after one GF: the local raw word is 12,13,9,5,6. Arbitrary lengths and many interfaces do not solve the outer confinement problem. This is a structural obstruction to indefinite confinement, NOT a universal exclusion of the GF calendar: contact with other boundary defects, cap or true center can invalidate the stock hypothesis and must be analyzed physically.

### Variable-calendar pivot
For single-clock analysis with left background raw 12 and first defect x, normalize the background back to 12 by complementing the output (the bulk flips each clock). Let r be the actual incoming reverse carry immediately to the right of x. Under F: if h=floor((x+r)/10)=0 the front advances by one with normalized new defect13; if h=1 the new normalized defect is 37-2x-r (using l=floor((x+1)/10)=1). Under G the normalized new value at the same index is 15-x-h+10l. G may erase the front when x=3 (opposite sign lift of normalized bulk u=3). Thus variable calendars allow an erasure mechanism absent from the protected GF front cycle. Repeated F can create such a value algebraically, but actual common-tail carry compatibility and a renewal substituting many fronts at the true center/cap are unsolved. No free selection of r is allowed in an actual orbit. This is the next constructive lane, not a claimed returning substitution.

## Verification status
Literal decimal diagnostic: 15,308 F and 9,692 G inputs, plus 2,400 physical GF front cases, both possible true-center parities, passed. These finite tests corroborate the identities; all-width statements are justified by the algebra above, not testing. Lean 4.19 executable absent from the current runtime; network installation unavailable (DNS failure). No accepted Lean theorem, no all-time seed, no P196 verdict. No changes to original Lean definitions.
