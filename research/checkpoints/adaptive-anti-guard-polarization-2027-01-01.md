# Adaptive even-k anti-overlap guard: polarization and linear return barrier

Status: analytical checkpoint, not Lean-compiled, not existence. No fixed eight-clock construction or FGFFG replay claimed. Issue 962 inaccessible (404) from this connector; the supplied source description is used. Scope is the explicit two infinite output species below, not proof that they exhaust the strict graph.

Let q=(q_0,...,q_{k-1}) be the folded raw sums, c=2 times the true middle digit or absent. Full symmetric raw row s=q|c|rev(q) (omit c if even). Normalize with carry b_0=0, d_i=(s_i+b_i) mod10, b_{i+1}=floor((s_i+b_i)/10), append b_L if 1. F is no append, G append. New folded row is formed by summing reflected normalized digits. This is literal original reverse-and-add.

For m>=2, r=2m-3, two odd-k sources (k=2m+1,c=2) are
A0 = [8](11,7)^m;
B0 = [8,18](7,11)^(m-1)[0].
Any anti-reflected guard-8 word is realized by N=(10^k-1)(10^k+E+1): choose E LSD digit e_0=2 and pairs e_{k-i}-e_i=q_i-9, using nonnegative digits <=9. Then q_0=8,c=2. A0 can use E=2 sum_{j=0}^m 10^(2j). No re-embedding during orbit.

Exact four-clock normalization (each F/G actual, all four outputs nonpal):
A0 -> [17,2](16,2)^(m-1)[15] c4 -> [8,10]9^(2m-2)[8,10] even -> [17,0]9^(2m-2)[18,1] even -> A=[8,8,10]9^r[8,10] c2.
B0 -> [17,16](16,2)^(m-1)[1] c4 -> [8,15,14]9^(2m-3)[3,5] even -> [17,11]9^(2m-2)[7,10] even -> B=[8,10,1]9^r[17,8] c2.
Verification of repeated blocks: for constant raw x<9, one incoming carry is absorbed and subsequent digit x; x=9 preserves incoming carry (digit9 or0); x>9 sets carry1 (subsequent digit x-9). For alternating (11,7),(16,2), each symbol resets carry to 1,0 respectively, so concatenating another complete pair changes only repeated interior. For the following homogeneous blocks, use this constant-run rule and align mirrored run endpoints. These are exact digit operations including true center, not guessed clocks.

## Arbitrary-growth polarization
From A, r>=5: exact actual calendar FGFGFGFFG at t9 gives
q=[4,12,7,15,11,11,14] 18^(r-4) [17,14,14,12], c=8, k=r+7.
From B, r>=9: exact calendar FGFGFGFGFFGFGFG at t15 gives
q=[4,11,12,14,17,14,11,7,9,7] 0^(r-7) [8,15,8,7,15,12], even, k=r+9.
For reproducible symbolic algorithm, a run (x,l) has l=a*r+b. Normalization emits (x+incoming)%10 once, updates carry, then repeats (x+carry)%10 for l-1 since the carry is now fixed. Append final carry if nonzero. Zip the digit run list with its reverse by taking min of remaining affine lengths, summing values, subtracting lengths; determine sign of each affine difference exactly for all r>=R (raise R only to exclude a crossing). Fold at true half length and retain middle if odd. This gives the displayed calendars and identities for all specified r, no numerical extrapolation. Literal independent replay of 3,639 symbolic rows across m=2..64 confirmed these transitions and first four clocks. No palindrome before polarization (exact mirrored digit comparison). At t=1,...,9 for A, sums q_1+q_(k-1) are 17,21,22,19,20,19,20,21,24; for B through t15 they are 17,20,22,27,15,27,17,14,10,22,28,19,22,25,23. Thus no return to ordinary anti-reflection regardless of head or center guard in those intervals.

## Calendar-independent theorem
For any internal folded interval [a,b] of 0 or 18, F retains [a+1,b-1] and G retains [a+1,b] of the same value. Indeed extreme raw x resets carry e=x/18 (0 or1). Under F both reflected digits have incoming e when q_(i-1),q_i,q_(i+1)=x. Under G the two raw entries are q_i and q_(i-1), and their incoming carries are determined by those same adjacent entries; both digits x-9e. No dependence on actual head or center beyond the interval being internal.

After j=f+g further actual clocks, the surviving interval is [a+j,b-f] (when nonempty). Folded width k' lies between k and k+g, and in fact grows by at most ceil(g/2). Therefore if j<=min(floor(k/2)-a,b-ceil(k/2)), both floor(k'/2) and ceil(k'/2) remain in the extreme interval. The anti-reflection i -> k'-i cannot hold, regardless of the actual calendar or outer/center guards: the reflected midpoint pair sums to 0 or 36, not 18. Also covers a bounded-moving anti axis with its midpoint pair still inside the interval (subtract the allowed shift radius from the margin).

A: [a,b]=[7,r+2], k=r+7 => no return through t=9+(r-7)/2, r odd>=7.
B: [a,b]=[10,r+2], k=r+9 => no return through t=15+(r-11)/2, r odd>=11.
Consequently no uniformly bounded-clock renewal into the ordinary anti-reflected class on either infinite species. This is not a no-return-at-arbitrary-time theorem.

## Exact one-step palindrome criterion (full raw row s)
F output palindrome iff all s_i<=9. Necessity: equality of reflected digits gives b_i=b_(L-1-i) and b_(i+1)=b_(L-i), since binary carry differences cannot cancel a multiple of10. In particular b_0=b_1=0 (b_L=0), and these equalities force b_(i+2)=b_i, hence all zero. Sufficiency immediate.

G output palindrome iff s_0=11 and all s_i in {0,11}. Necessity: outer output digit is1, so s_0 mod10=1; s_0=1 cannot generate final carry, hence11. Induct on i: previous s_(i-1) in {0,11} forces b_i=b_(L-i+1)=s_(i-1)/11 by raw symmetry. Output palindrome gives d_i=d_(L-i)=b_i+b_(L-i). Consequently s_i=b_(L-i)+10 b_(i+1), so s_i in {0,1,10,11}. Since s_i !=9, its outgoing carry is independent of incoming carry. Reflection then forces b_(i+1)=b_(L-i), hence s_i in {0,11}. Sufficiency: these raw values force b_(i+1)=s_i/11 and d_i=b_i+b_(i+1); palindrome follows by symmetry with outer digits1. If the source has true center, its raw center is even, so center must0 in the G-pal case. In particular any surviving raw18 excludes BOTH F and G palindrome.

A remains safe beyond t9 through every step whose source still contains a surviving18. The interval argument gives safety at least through t=9+(r-5)/2+1 for odd r>=5 (relative to A, not A0). B's zero run only blocks anti-return, not palindrome.

## Blocker / next direction
A bounded or bounded-axis-shift complementary renewal fails on these explicit families. A width-dependent return remains possible only after boundary fronts interact with the anti midpoint, or with a genuinely different non-anti species. Need a forward rank controlling surviving extreme stock versus actual width increase, or a constructive variable-clock crossing theorem; current interval loses stock and is not inductive forever. No finite Lychrel seed established. No Lean binary available; statements are analytic and symbolic Python checked, not Lean4.19 certificates.
