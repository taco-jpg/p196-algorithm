# Signed moving-cap quotient: carry-debt separation and exact contact recharge
2027-01-01. Continuation of main 88c8d08e11a2dcc85c0123f03e20cb6722f8ef71, research/checkpoints/variable-cap-residual. Exact paper proofs and independent Python arithmetic cross-checks; NOT a Lean certificate or a Lychrel existence proof. No prescribed clock, no fixed-width enumeration.

## 1. Exact carry-debt identity and separation

Retain the original definitions a,D=10^a,u,e=floor(2u/10),v=2u-9e,H=A+rev_a(B)+e,g=[H>=D],J=9B-uD,K=9rev_a(A)-uD,S=J+K. Assume u in 1..8 and scalar core long enough for the exact cap map. Index raw mirrored sums q_i from outer to inner, i=0..a-1. Let b_a=e, b_i=floor((q_i+b_(i+1))/10), h_i=q_i+b_(i+1)-10b_i. Thus b_0=g. Define E=sum_(i=1..a-1)(b_i-e)10^(i-1).

J'=S and
K'=10^g(S+99e-90g-891E)+9g.

Indeed Q=sum q_i 10^i=B+rev_a(A); sum h_i 10^i=Q+eD/10-10g-99 sum_(i=1..a-1)b_i10^(i-1). Insert this into 9rev_(a+g)(H)-v10^(a+g), using rev_(a+g)(H)=10^g sum h_i10^i+g. The constant e terms simplify to 99e. This is independent of legal scalar padding, as in the original quotient.

Modulo 81, K'-10^g J'=18e. If G and J'=K', then S+2e=0 mod9. Since S=-2u mod9, this requires u=e mod9, impossible for u=1..8. Therefore every G within the scalar representation is safe. If F and J'=K', mod81 gives e=0, then exact identity gives E=0, hence all b_i=0. This is equivalent to all cap raw sums <=9 and u<=4, i.e. no carry anywhere. Conversely a carry-free addition is palindrome. More generally ANY same-width reverse-add is palindrome iff no carries: equal reflected output digits force their incoming and outgoing carries to agree (difference of two bits cannot equal ten times a nonzero difference of bits); induction from the two zero exterior carries forces every carry to vanish.

## 2. Exact balanced-block release and exceptional repair

Now index cap raw sums q_j from INNER to OUTER, j=0..a-1, and let k be the maximal inner run of q=2u. Write p for the low-side carry into the innermost raw pair and c=floor((q_0+p)/10). The true high input there is e. For F, a trim occurs iff c!=e. With no trim the inner output digits are (q_0+e) mod10 and (q_0+p) mod10. For G, a trim occurs iff q_0!=2u (u=1..8). With trim the new innermost pair is ((q_0+e) mod10, v-e+c).

If k>=1, F releases exactly k or k-1 pairs: all balanced sums reset both carries to e, so the first k-1 outputs are v,v, while the outermost of the block is released iff its incoming low carry is e. No defective pair can be released after that because equal output v,v, with inward high carry e and low outgoing e, requires q=2u.

If k>=1, G releases exactly k-1 pairs. Its high output shifts by one relative to its low output. Each of the first k-1 new cap pairs has both digits v. The next pair cannot have both v: if a next old raw sum exists, its high digit v would require q=2u or q=2u +/- 10, and the latter gives the wrong low carry into the balanced block. If all old pairs balanced, true G requires e=1; the low outer digit is v-1, so the final new pair cannot release.

A defective innermost sum q_0!=2u can first become balanced on the very next state only on a true G with q_0=2u+9(1-2e). For F trim the new defect is c-e=+/-1; for F no trim its defect is 2(q_0-2u)+p-e, nonzero. For G the new defect is q_0-2u+9e-10h+c, h=floor((q_0+e)/10). For q_0!=9 we have h=c, giving the claimed unique exceptional values; q_0=9 cannot give zero (the sign is positive for e=0, negative for e=1).

Stronger repair theorem: on this exceptional G let ell be the maximal inner block in the alphabet {v,v+9}. After the trim (a'=a+1) the new raw word begins with EXACTLY ell balanced pairs of sum 2v. Proof: q_0=v+9s_0 with s_0=1-e, so the inserted innermost digits are v+e-s_0 and v+s_0-e, sum 2v. For each q_j=v+9s_j with s_j in {0,1}, both outgoing carries equal s_j independently of input, and for j>=1 inside the alphabet the new raw sum is
 (v-s_j+s_(j-1)) + (v-s_(j-1)+s_j) = 2v.
At the first nonalphabet q_j, balanced output would require q_j=v-y+10x with high outgoing x and low outgoing y. Since 1<=v<=8, if x=0 then q_j<=8 and y=0; if x=1 then q_j>=10 and y=1. Thus q_j=v or v+9, contradiction. At the exterior if ell=a, true G implies s_(a-1)=1 and new outer sum 1+(v-1)=v, not 2v. Thus ell is exact.

If the following clock is genuinely F, the repair releases ell or ell-1 pairs there, and cap width change over GF is <=2-ell. Deficit (2a-G_count) changes by <=3-2ell. For v>=5 the second F is safe; the first G is safe in the scalar regime. This is an exact arbitrary-length resource recharge, not an average or heuristic.

Necessary consequence: any all-time safe scalar-core orbit satisfying the resource bound must contain infinitely many exceptional repair G events. If eventually always defective, every G trims and F never releases, so deficit grows at least by the number of G. If eventually always balanced, cap width never increases, and every F must release >=1 or create a defect; infinitely many F would exhaust the cap. True head sum h=leading+last is >=1; F sends h to 2h+j (j=0 or1), G sends h to 1+(h mod10). Thus at most four consecutive F and at most three consecutive G, with both clocks recurring. Any finite-to-infinite proof based on centered scalar cores must either prove the necessary repeated repairs with sufficient aggregate release, or handle contacts.

## 3. Genuine zero-core and single-digit contact recharge (not merely long-core model)

Let T(N)=N+reverse(N) with original decimal reversal. Let v in {5,6,7,8}, z=2v-9, and take an actual positive integer of even length L=2a or odd L=2a+1 (a>=3). For the odd case its sole central digit u obeys v=2u-9 floor(2u/10), with e=floor(2u/10). Require only an inner block of ell>=3 raw pairs in {v,v+9}; the remaining outer raw pairs are arbitrary. Require outermost raw sum h in {10,12,13,14,15,16,17}. This forces actual G then F: first G gives leading digit 1 and last digit h-10, so G is nonpal and new head sum h-9<=8 forces F. For odd contact with innermost category s_0!=e the intermediate even center is unequal, so h=11 can also be permitted there.

At even contact, q_0=v+9s_0 forces center carry s_0 and the actual next central digit is v. The next ell-1 mirrored pairs have raw sum 2v by the shift calculation above. At odd contact, the actual next central pair is (v+e-s_0,v+s_0-e), sum 2v, and the next ell-1 adjacent pairs also sum 2v. These are exact center digits, not hypothetical padding. Since v>=5, the following F has a carry (hence is nonpal), and inward/outward propagation through a consecutive 2v block gives output digit z on both sides except possibly at its outermost pair. Thus the actual second iterate has a centered z run of length at least 2ell-3 for even L, and 2ell-2 for odd L (equivalently (L mod2)+2ell-3). This length is at least 3. Its cap width is <=a-ell+2. This provides genuine contact recharge while retaining an arbitrary outer cap. Example: 675859839366 -> 1339798797942 -> 3837777777273, with inner alphabet [17,8,17,8] for v=8, outer sums 13,12, and a five-digit or longer centered 7 run. Both steps are safe.

Full alphabet specialization (all a raw pairs in {v,v+9}, outermost v+9) gives a closed-form output, not just a bound. The first G has leading 1 and trailing v-1, and all its interior raw sums are 2v, exterior sum v. The second F has leading v+1 and trailing v. Its exact digit word is
 (v+1), z, z^(L-3), (z-1), v.
Thus new cap width exactly 2, A=10(v+1)+z, B=10(z-1)+v, scalar core length L-3. Examples:
 999888 -> 1888887 -> 9777768 (even zero-core)
 9994888 -> 18879887 -> 97777768 (odd single-center, unequal mixed center after G).
For v=5,6,7 these full-alphabet outputs lead to palindromes after respectively 2,3,2 additional genuine steps for core length >=3, by exact cap trajectories:
 (2,61,5,1) -> (3,111,221,2) -> (3,233,332,4);
 (2,73,26,3) -> (3,135,663,6) -> (3,502,194,3) -> (3,993,399,6);
 (2,85,47,5) -> (3,160,105,1) -> (3,661,166,2).
The v=8 full-alphabet state (2,97,68,7) has no proven resource bound. The full-alphabet coalescence alone therefore does not give a regeneration theorem; it erases the choices. Partial alphabet contact retaining arbitrary outer cap is the stronger next target.

## 4. Verification and exact next target

Independent Python checks passed 20,000 arbitrary-width carry-debt/release tests, 10,000 actual full-alphabet GF contact tests, 10,000 structured repair-word trials (true G cases only), and 10,000 actual partial-alphabet contact tests. Widths extend to 80; these are identity cross-checks, not a bounded-width graph search or long-survival evidence. No Lean/lake/elan executable in current container, so strict warnings and official kernel axiom audit were not performed. No Lean acceptance claimed.

Remaining decisive task: prove a physical return to the partial-alphabet contact family (or a uniform bound on the signed deficit with infinitely many repairs), retaining enough exterior information to regenerate the inner alphabet. Neither recurrence nor existence of finite recharge packets alone proves an infinite orbit. No finite positive decimal Lychrel seed has been established.
