# Signed unit-pulse plateau conjugacy (2027-01-01)

Status: exact paper theorem, arbitrary-width positive physical flat and growing constructions; **not** an infinite Lychrel orbit. Independent original-integer replay passed 4,324 physical paired constructions. Lean source is a draft, not kernel-checked: no Lean/elan/lake locally and direct release download is blocked by DNS. No schedules changed.

## 1. Numeric pulse rigidity, independent of carries and output widths

Let f(n)=n+rev(n) in the original decimal semantics, and C,N be positive canonical integers of the same true width L>=2. Let Q_C,Q_N be their length-L symmetric raw mirror-sum tapes, units first, and r=Q_C-Q_N (integer coefficients in [-18,18]). Thus f(C)-f(N)=eval10(r).

Suppose f(C)-f(N)=11*10^p, 0<=p<=L-2; put q=L-2-p. The **unique** possible tape r is:

- p<q: +1 at p and q+1, -9 on [p+1,q], zero elsewhere.
- p=q: +1 at p,p+1, zero elsewhere.
- p=q+1: +11 at p alone.
- p>=q+2: +10 at q+1 and p, +9 on [q+2,p-1], zero elsewhere.

These tapes really are symmetric. Their evaluations are exact: low case 10^p+10^(q+1)-9 sum_(i=p+1)^q 10^i=11*10^p; high case 10^(q+2)+10^(p+1)+9 sum_(i=q+2)^(p-1)10^i=11*10^p. The two middle cases evaluate directly.

Uniqueness, using a stronger bounded-symmetric injectivity version of the known same-next argument: subtract two candidate symmetric tapes, obtaining symmetric z with |z_i|<=36, eval10(z)=0. Strip paired zero endpoints until a nonzero first and last coefficient a remains. The units equation forces a divisible by 10, so |a|>=10. The leading a*10^k then exceeds the maximum magnitude of all lower terms, 36*(10^k-1)/9 < 4*10^k. Contradiction. This also covers the length-one case.

**Odd source width is impossible for every internal p:** p=q cannot occur; the true central coefficient of the low case is -9, the high separated case +9, and the high adjacent case +11. Each is odd, whereas Q_C and Q_N have even true central raw coefficient. This is a numerical obstruction, not a condition of digitwise domination, common output width, or a prescribed carry calendar. It does not exclude p>=L-1 or different input widths.

The sum of r is 2+9(p-q) in all cases. Therefore the source digit-sum difference is forced:
  sd(C)-sd(N)=1+(9/2)(p-q).
For a *literal digitwise* unit-pulse output (equal output width and output digits differ by +1 only at p,p+1), sd(f(C))-sd(f(N))=2. Summing the ordinary column carry equations, including the terminal slot, gives sd(f(X))=2sd(X)-9 K(X), where K counts outgoing carry ones. Hence
  K(C)-K(N)=p-q.
Every literal unit-pulse regeneration at common input width needs this signed burst of carry disagreement. A uniform bound |K(C)-K(N)|<=B pins any regenerated pulse to |2p+2-L|<=B. Any off-center renewal with unbounded separation needs unbounded signed charge, even if physical time between renewals is variable.

## 2. Actual arbitrary-width growing and flat sign-switch branches

Take even L, q=L-2-p, lo=min(p,q)>=3, hi=max(p,q), hi-lo>=2. Set a symmetric raw baseline B_i=9 except the three outer mirrored pairs (i=0,1,2), which are (3,10,8) for flat or (18,8,9) for growth. Let r be the tape above.

For the high pulse p>q, set B_i=8 at lo,lo+1,hi,hi+1, then Q_N=B, Q_C=B+r. For low pulse p<q, keep B as given and take Q_C=B, Q_N=B-r. All coefficients lie in [0,18]. Realize either raw tape by choosing the more significant digit of each reflected pair to be min(9,Q_i), and the other Q_i-min(9,Q_i). The leading digit is positive, and an odd raw coefficient makes each actual input nonpalindromic. The even center is a genuine pair, not an artificial padding cell.

Actual carries agree outside [lo+2,hi+1] and differ by +1 throughout that interval for the high pulse or -1 for the low pulse. This follows directly from the entrance pair (8,18), through interior (9,18), and the exit reset (8 or 9 with the corresponding carry). For the common outer caps: flat starts at raw 3, the shared raw10 produces carry, raw8 resets, and the final raw3 gives last high digit4; units3. Growth starts raw18, raw8 resets, final raw18 forces a real extra leading1 and units8. Thus both outputs are safe (flat first4/last3, growth first1/last8). Substitution in d_i=r_i+e_i-10e_(i+1) shows exactly d_p=d_(p+1)=1, every other d_i=0, and common extra high digit for growth. Both physical numerals have width L+g, no imaginary leading or center digits.

Example L=14:
- Low flat: 39899990000010 -> 40899999999903; 39889999990010 -> 40899999988903.
- Low growth: 98999990000009 -> 188999999999998; 98989999990009 -> 188999999988998.
- High flat: 39889999990010 -> 40899999988903; 39888990000010 -> 40888999988903.
- High growth: 98989999990009 -> 188999999988998; 98988990000009 -> 188988999988998.

The low branch converts a long negative signed raw plateau plus two positive endpoint charges into an actual positive localized unit pulse; the high branch is its different positive counterpart. The cap-normalized growing branch is genuine one-clock regeneration **of a paired discrepancy**, not a return of either trajectory to its own initial class. These are not the fixed antecedent of the universal 88 root; reference and perturbed trajectories are both arbitrary-width actual numbers and both safe.

## 3. Coalescent reembedding and carry-charge budget

At common width L, write r_i=Q_C,i-Q_N,i. For any specified interior adjacent unit pulse d (two digits +1, all others zero), there exist same-width, same-next representatives C*,N* with C* - N* literally d digitwise iff r_i=d_i+d_(L-1-i). Necessity uses the bounded symmetric injectivity above. For sufficiency, split each reflected raw Q_N,i between digit capacities 9-d_i and 9-d_j; their sum is 18-d_i-d_j, at least Q_N,i because Q_C,i<=18. At the true odd center divide the even raw Q_N by two. At endpoints d=0 and positive raw outer sum permits a positive leading digit. Set C* digits = N* digits + d. Both exact physical successors are preserved. This criterion does not assert that the actual pair is already digitwise ordered.

For two arbitrary original trajectories, irrespective of widths, let Delta_t=sd(C_t)-sd(N_t), H_t=K(C_t)-K(N_t). Then Delta_(t+1)=2Delta_t-9H_t and
  Delta_T=2^T Delta_0-9 sum_(i=0)^(T-1) 2^(T-1-i) H_i.
A return to a unit digit-sum pulse from Delta_0=2 requires T divisible by 6 and weighted charge 2*(2^T-1)/9. If H_i<=B throughout a tail and Delta_t>9B at its start, Delta increases strictly forever, precluding Delta=2. This is independent of a fixed macro length, raw order or output width.

For the actual original U=9^a 88 9^b versus C_0=10^(a+b+2)-1, a,b>=4, |a-b|>=5, the first four clocks have H=0. Put L=a+b+2, E=10^a+10^b. For t=1..4 the literal deficit C_t-U_t=11^t E. The base cap-only words are 1 9^(L-1) 8; 10 9^(L-1) 89; 10 9^(L-1) 890; 208 9^(L-3) 791 (the middle lengths follow total width L+t for t<=3 and L+3 at t=4; equivalently use the actual integer baseline iterates, not these display words). More precisely their widths are L+1,L+2,L+3,L+3, with literal caps (1,8),(10,89),(10,890),(208,791), and all remaining digits 9. Guard ensures both disjoint five-digit deficit windows stay in the 9 background; padded reverse of 11^t at block width t+2 for t=1,2,3 is 10*11^t, using the palindromic binomial digits. Thus the exact deficit updates multiply by 11 through clock 4. Digit sums are Delta=2,4,8,16,32. No cap scan is used in this proof. In particular a global H<=3 tail beginning at clock 4 cannot ever recover a unit digit-sum pulse. Signed contact must supply a larger charge.

For comparison, if at any time the actual same-width reference C_t (whose digit sum is divisible by 9) is not a repunit of 9s and Q_C>=Q_N coordinatewise, then sd(N_t)<=sd(C_t)<=9L_t-9. No same-next representative of N_t can be an all-nine word minus a single 11 pulse: that representative would have digit sum 9L_t-2. Here the same-width rigidity is essential; different-width aliases have not been ruled out for arbitrary cap-normalized families. For the literal interior U itself, its forward output starts 1 and ends 8, excluding a larger-width flat predecessor (a flat output's first digit is the last digit or one greater).

## 4. What is and is not closed

The exact signed plateau inverse and physical sign-switch branches reduce the target to a specific nonlocal renewal problem: from one actual localized paired discrepancy, drive the two original trajectories to the specified positive/negative plateau (or through the coalescent raw condition) at a larger even source width, preserving nonpalindromicity of the target trajectory at every physical clock. No recurrence doing this has been proved. The arbitrary-width incoming branch alone is not a bounded-root recursive class. The charge result excludes bounded signed-charge off-center reset grammars and odd source widths, not general decimal Lychrel existence. No conclusion about 196 or any other infinite seed.

Replay: verify.py checks 4,324 physical paired constructions, all pulse tapes for widths 2..100, exhaustive forward images at widths 2 and 3, and separated four-clock prefix controls. The algebraic proof, not the finite tests, gives the all-width claims.
