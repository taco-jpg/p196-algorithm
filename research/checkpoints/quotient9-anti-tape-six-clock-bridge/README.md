# Quotient-nine anti-tape six-clock bridge

Let C be a padded binary decimal word of even width M, whose LSD-to-MSD bits c are complementary under reflection (c_i+c_(M-1-i)=1), beginning1 and ending0. Its successive constant run lengths are even and at least4. Put Q=10^M, R=(Q−1)/9, D^±=sum of 10^i at rises/falls respectively (D^+ rises, D^- falls), D=D^-−D^+=9C+1. Reflection fixes each transition polynomial under i↦M−i.

Use original positive integer reverse-and-add, starting N0=9m with m=8R−5C+3−3Q/10, i.e. LSD quotient digits [6], interior 3/8 anti tape, [5] at MSD. Exact calendar F,G,F,G,G,G. After 3 clocks N3=99W3 and thereafter:
* W3=Q+C.
* W4=2Q−8C.
* W5=12Q−10R+12C−1.
* W6=22Q+790R−778C+88, equivalently N6=10868Q+8580−8558D.

Proof: in 9m=10m−m, subtraction borrows equal the high/low indicator 1−c on strict interior (initial and terminal guard as stated). For a full width M+1, the quotient map m↦m−rev_M(m)+11B where B is reflected binary borrow tape gives m1 digits LSD [1], interior y=6/5 anti, [0,1]. Product 9m1 is short (terminal rise into1), and its quotient map is m2=m1+(−rev_(M+1)(m1)+11B1)/10. The exact digitwise expression for m2 is endpoints2 and interior 1+c_i−c_(i−1), i=1..M−1, extending c0=1,c_(M−1)=0. Thus m2 is a palindrome. The borrow in its 9-multiplication at each interior i has b_(i+1)=1−c_(i−1), and endpoint bits1. Reflecting gives B2=Q+C exactly, so N3=99B2 by the full quotient recurrence.

In 99W=100W−W, borrow b_(i+1)=[w_i+b_i>w_(i−2)]. With padded full width L, B consists of reversed b1..b_(L−1), and rev_L(N)/99=B−rev_(L−2)(W). For short width L−1 actual reversal is padded reversal divided by10. At W3, the duplicate bit pairs give B=100(R−C)+11 and short width. This yields W4. At W4 its lag-two borrow gives B=100C+11Q, rev_(M+1)(W4)=Q+10R+80C+1; this yields W5. At W5 digits before normalization are 1 at units, 2c_i+c_(i−1)−1 in interior, 11 at position M. Signed normalizer −1 holds after the second zero of each zero run through its next rise; top carry1. Thus rev_(M+2)(W5)=200R+780C−10Q+21−99D^-. Its lag-two borrow agrees with c except +1 at the first two positions after each fall and −1 at a rise and its successor (run length≥4), hence B=1000(R−C)+11D^-−110D^+. Adding cancels transition monomials via D^-−D^+=9C+1, yielding W6.

Safety: N0 top5/units4; N1 top95/last49 (the interior y contains both5 and6 with lower contribution strictly above repeating5 threshold); N2 lead1/units8; N3 top99/last89; N4 lead1/units8; N5 lead1/units9; N6 positive with trailing0. All seven actual numbers nonpalindromic. These are finite parametric trajectories only, no recurrence or Lychrel proof.

Run `node bridge.js`. Independent root replay exact blob a30d5bce73f52abe1d5735484969556e15744044 PASS 340 run vectors, 2040 original transitions, 2380 safe rows, exact lag2 borrow and reversal identities.
