# Nonlinear 7/16 run contacts and exact return-ancestry obstruction

Agent 1081, 2027-01-01. Scope: ordinary decimal reverse-and-add, full canonical raw digit-sum word; mathematical derivation plus separate integer replay. **Not a Lean-checked theorem, not a Lychrel existence proof.** No new branch/PR. Lean 4.19 executable was unavailable in this runtime. Existing original definitions: lean/P196/Foundations/LychrelDigitSums.lean (Lychrel196.step, orbit, Palindrome, IsLychrel).

## 1. Full-word exact update, including both ends and center

For a positive width-L integer with digits indexed least significant first, let q_i=d_i+d_(L-1-i). Then q is symmetric, q_0>0, and an odd-width center is even. Conversely these conditions and 0<=q_i<=18 realize a canonical positive integer. Set c_0=0, c_(i+1)=floor((q_i+c_i)/10), e_i=q_i+c_i-10c_(i+1). Append e_L=1 exactly when c_L=1 (G); otherwise F. The next raw word is the sum of this actual digit word and its reflection. This is the original operation, not a padded or external-clock model.

For strict q (no 9), let h_i=1[q_i>=10], u_i=q_i-9h_i. At F, with h_-1=h_L=0, the exact full update is
q'_i=2u_i+h_(i-1)+h_(i+1)-2h_i.
At G (strict high head), the full width-L+1 update is q'_0=q'_L=u_0, q'_i=u_(i-1)+u_i (1<=i<L). The latter follows by adding e_i and e_(L-i): the two boundary carry corrections cancel. These identities are valid at the actual center by reflection, including when the width changes parity.

Immediate information-loss obstruction: for a in 1..8, any symmetric strict binary alias payload q_i in {a,a+9} with high head a+9 has an actual G, and its entire next raw word is [a,(2a)^(L-1),a], independent of all run boundaries. Any two such canonical integers of the same width coalesce as actual integers after two additions. Thus direct G cannot preserve a nontrivial run-boundary payload of this type.

## 2. Exact nonlinear contact extraction, not an affine filter

Let b_0,...,b_(L-1) be symmetric binary, both ends zero, every maximal constant run length at least 2, and at least one high run. Start q_i=7+9b_i with true center admissible (if L odd, center b=1). Let P={p: b_(p-1)!=b_p}; write s_p=b_p-b_(p-1). Extend b_-1=b_L=0. Define D_i=b_(i-1)+b_(i+1)-2b_i.

The first step is actual F with q^(1)_i=14+D_i. Run lengths >=2 imply D in {-1,0,1}, D_0=D_(L-1)=0. Thus every q^(1) is strict high and the second step is actual G. Its full width L+1 word has both ends 5 and interior
q^(2)_i=10+D_(i-1)+D_i=10+sum_(p in P) s_p (1[i=p-1]-1[i=p+1]).
The two terms from one wall cancel at p itself. Contributions overlap iff consecutive walls are distance two. The value 8 occurs exactly at i=p+1 for a high run b_p=b_(p+1)=1 of length exactly two; 12 occurs exactly at the analogous length-two low run. Both 8 and 12 have immediate neighbors 10. Every other interior value is 9,10,11. The first/last interior value is >=10. In particular every 9-run is bounded on both sides by strict high cells, since no 9 is adjacent to an 8 or to the head 5.

The third clock is F (head 5). Actual carry outputs on q^(2), read from either side, are zero exactly on the two ends and the 8 cells, one elsewhere. Hence the same F formula applies with h_i this carry-output bit, including 9. The resulting word q^(3) has:
* both ends 11;
* 18 exactly at the length-two high-run sites (an 8 with both incoming carries 1);
* 0 at each 9; 1 or 2 at each 10; 3 or 4 at each 11; 6 at each 12;
* each 18 has immediate neighbors 1; each 6 has immediate neighbors <=2; the first/last interior value is 1 or 3.
For the neighbor assertions, an isolated 8 is flanked by 10 and resets its incoming carry on each neighboring 10 on precisely one side; a 12 is flanked by 10, whose output sum is at most 2. No 10 is adjacent to two carry-zero cells, because contact sites are at least four apart and separated from the ends by >=3. This accounts for every physical cell including the true center.

The fourth clock is G (head 11; q^(3) is strict). Thus q^(4) has width L+2, both ends 2, and its interior is the adjacent sum of u=q^(3)-9[high]. Each original length-two high run at p now produces exactly the pair q^(4)_(p+1)=q^(4)_(p+2)=10. These are ALL the high cells: 18 reduces to 9 with adjacent 1; 6 has adjacent <=2; the remaining reduced values are <=4 (including the head reduced 2). Distinct pairs cannot overlap. This is an exact nonlinear contact-count rule, valid for arbitrarily many runs and arbitrary lengths, not just a sampled period.

Safety: initial head raw sum 7 is odd, so initial integer nonpalindromic. Actual clock 1 is F with a high input cell, clock 2 G with head 14 !=11, clock 3 F with a high input cell, clock 4 G with head 11 but first interior 1 or 3 outside {0,11}. By the original exact carry criteria all four are nonpalindromic. Clock 5 is F with head 2, and is palindromic iff there were no length-two high runs. Thus the run grammar with all high runs >=3 has its first palindrome exactly at clock 5, regardless of widths or number of runs. For contact-bearing rows clock 5 is safe, but this does not establish future safety.

There is an actual nonlinear head fork. At q^(4), the first interior value is 5 iff the outer low run has length 2 and is 3 otherwise; its next interior value is low (earliest contact pair begins at index 3). Clock 5 yields head 4 and first interior 10 or 6, respectively. Clock 6 is F and yields head 9 or 8, respectively. Hence the same macro does not assign a fixed next head calendar to arbitrary outer run lengths.

## 3. Exact all-width predecessor classification for the 7/16 grammar

Let y be a canonical symmetric raw target over {7,16}, y_0=7. This section concerns ANY predecessor integer, not merely a strict/run-coded predecessor.

### F predecessor
At each folded column, let a be incoming carry on the low side, d outgoing carry on the high side, b outgoing low-side carry, c incoming high-side carry. A source coefficient q in [0,18] must satisfy b=floor((q+a)/10), d=floor((q+c)/10), y=2q+a+c-10(b+d). Enumerating the four binary port pairs gives the following unique (b,c,q) in each case:
| (a,d) | y=7 | y=16 |
|---|---|---|
| 00 | (0,1,3) | (0,0,8) |
| 01 | (1,1,13) | (1,0,18) |
| 10 | (0,0,3) | (0,1,7) |
| 11 | (1,0,13) | (1,1,17) |

The actual outside port is (0,0). A 7 toggles port XOR; a 16 preserves it. For even target width, the true center requires the final ports equal, so an F predecessor exists iff the number of 7s in the first half is even (equivalently total number of 7s divisible by 4). Sufficiency: use the unique table through the half, reflect the q coefficients, join the equal center ports, and realize the symmetric source with head q=3. All carries are consistent with the canonical original operation. For odd target width the center must be 16; the true central source q must be even and satisfy q+a=8+10d, so the exact additional condition after scanning the half is a=0; set q_center=8+10d.

### G predecessor (including possible neutral 9s in the source)
Write M=target width-1, source q symmetric of width M. Let A_i=c_i, B_i=c_(M-i) from the actual full carry word. Since y_0=7, e_0=6 and final carry=1 force q_0=16, A_1=B_0=1. Set z_0=7. Suppose A_i=B_(i-1) and z_(i-1)=q_(i-1)-9 B_(i-1). By the exact G pairing,
y_i-z_(i-1)=q_i+B_i-10 A_(i+1) (1<=i<M).
A mismatch A_(i+1)!=B_i between the carry outputs at mirrored positions requires q_i=9; the right side would be -1 or 10. Inductively z_(i-1) is in {0,7,9}; neither -1 nor 10 is possible for y_i in {7,16}. Thus the outputs match, z_i=q_i-9B_i is in [0,9], and z_i=y_i-z_(i-1). Consequently z_even=7 and z_odd in {0,9}. Reflection at the opposite actual end gives z_(M-1)=7, forcing M odd, i.e. target even width. Every pair y_(2j+1),y_(2j+2) is identical because it equals 7+z_(2j+1).

Conversely, if target width is even and all interior pairs starting at index 1 agree, define z_even=7, z_(2j+1)=y_(2j+1)-7. This z is symmetric. Choose the source q_i=16 for z_i=7, q_i=0 for z_i=0, q_i=18 for z_i=9. It is symmetric, strictly avoids 9, has positive high head and even central q, and produces precisely the target by the strict G identity. So this is an iff, not merely a restriction on strict predecessors.

## 4. Consequence for recursive run substitution

An entire even-width family of 7/16 contact words is root-only: if the total 7 count is 2 mod 4 and the outer low run length is even (with a nonempty high run), neither an F nor a G predecessor exists. The F obstruction is the true center XOR; the G obstruction is the required pairing starting at index 1, which would force the outer low run length odd. Thus no positive-time original orbit can enter that family, and no autonomous macro can return to it at a larger width. For example [7^2,16^2,7^2,16^2,7^2] has two extracted contact markers but cannot be a recurrent raw word. This eliminates an infinite nonlinear run-template family, not just a finite sample.

Remaining constructive pivot: restrict to predecessor-accessible contact-bearing rows, seek a genuine return with nondecreasing independently variable stock, and track the flanking run markers after the fifth clock. The present extraction consumes the original 7/16 payload, and neither the head fork nor the new 10 pairs provide a recurrence. No all-time safety claim.

## Evidence limits

Independent Python replay (companion script p196_run_contact_1081.py): 292 admissible symmetric run rows through width 22, 1,752 original integer additions, 275 length-two contacts; 103 rows fall in the predecessor-excluded classification. Every positive inverse construction was replayed as an actual integer addition. The finite replay supports arithmetic review only; the all-width assertions above follow from the written carry derivations, and have not been kernel checked. Separately, an exploratory compressed-run return search found no monotone same-skeleton return in its sampled 5,000 initial patterns; this is not a nonexistence proof and is not used in the assertions.
