# Exact physical central-stock law and arbitrary two-clock halo rank gain

Date 2027-01-01; agent #1122, continuation of opposite_calendar.md.
Status: universal paper derivations + independently executed literal integer replays; no new Lean-kernel acceptance, no all-time closure.

## 1. Exact central-stock law (0 and 18, even at true center)

For an actual positive n of width W let q_i=d_i+d_(W-1-i), LSD first, c_0=0, c_(i+1)=floor((q_i+c_i)/10), and g=c_W in {0,1}. The physical next digits at i<W are y_i=q_i+c_i-10c_(i+1), followed by digit 1 iff g=1. For fixed k in {0,18}, let r be the minimal radius with q_i=k on [r,W-r); equivalently r=1+max min(i,W-1-i) over q_i!=k, or 0 if none. Define signed stock s=W-2r. If r>=1 and s>=1, let e_i=q_i for k=0 and e_i=18-q_i for k=18, i<r. Thus e_(r-1)>0, e_i in [0,18]; define
 S=sum e_i*10^i, H=sum e_i*10^(r-1-i), X=10^r.
We have X/10<=S<2X and H<2X. By reflection symmetry, the value of the full raw deviation is S+H*10^(W-r).

For k=0 the actual F(n)=S+H*10^(W-r), g=[H>=X], and put A=S,B=H.
For k=18 the actual F(n)=2*(10^W-1)-S-H*10^(W-r). Its growth is g=[H<X]; in the actual new width W+g the canonical digit complement is
  10^(W+g)-1-F(n)=A+B*10^(W-r),
  A=S+1, B=H+(10^g-2)*X.
The branch test follows from W-r>=r+1 and S+2<10^(W-r), with the equality H=X yielding flat. In both cases A<10^(W-r), B>=0 and B<10^(r+g). Thus the two caps are genuinely disjoint, with no padded fictitious terminal. Their canonical digits are the actual digits (k=0) or actual nine-complement digits (k=18). Their mirrored sums are the corresponding next raw deviations.

Flat: if A<X, A>=X/10 fixes a nonzero deviation at radius r, and both caps fit radius r. If A>=X its new leading digit forces radius r+1. Growth: if e_(r-1)!=10 then B mod 10=e_(r-1) mod 10!=0, so its physical position W-r reflects to position r in width W+1 and forces radius r+1. If e_(r-1)=10, A>=X forces the same. Both caps fit radius r+1. Consequently for either extreme, including the final exhausting clock (negative stock means no central run),
  r'=r+g+(1-g)[A>=X],
  s'=s-g-2(1-g)[A>=X].
All arithmetic is nonnegative actual digit arithmetic. This law applies to arbitrary asymmetric cap contents, signed-packet layouts or same-width same-next representatives.

In particular, an all-time positive centered-0 or centered-18 stock is impossible: on every physical G, stock decreases by exactly one; on flat clocks it never increases. A positive orbit is strictly increasing and therefore has infinitely many width growths. This uses no density estimate. Centered-18 with positive stock has a q=18 column, excluding palindromic outputs by the original flat and growth palindrome characterizations; centered-0 does not automatically imply safety. A nonpal source cannot have r=0 for either extreme. This obstruction concerns consecutive extreme phases; it does not rule out leaving them and later regenerating a different bulk.

## 2. Arbitrary uniform nonextreme bulk: exact halo absorption at growth

Now take k in [0,18], r>=1, s=W-2r>=3. Let a=c_r, b be the stable carry across the central k run: b=0 if k<9, b=1 if k>9, b=a for k=9. Set d=k-9b. The next central bulk is 2d because all interior output digits equal d. Define h as the maximal length of the suffix of the low-side cap q_0..q_(r-1) consisting only of the two symbols d,d+9 when 1<=d<=8. Set h=0 for d=0 or 9. Then the exact next radius relative to 2d is
  flat:   r'=r+[a!=b], s'=s-2[a!=b];
  growth: r'=r+1-h,    s'=s-1+2h.
This is a stock-replenishment mechanism with arbitrarily long, nonuniform two-symbol halos, not a cap census or finite-horizon surrogate.

Proof of flat: at index r, q'_r=2d+a-b, and all further central pair sums equal 2d. If a=b, write x=q_(r-1)=k+e!=k, u=c_(r-1), v=c_(W-r+1). At index r-1, q'_(r-1)-2d=2e+u+9b-10v. Equality would force u=b by parity, then v=a=b by the identical actual input x and equal incoming carries, hence e=0, contradiction.

Proof of growth: because the true width increases by one, q'_i=y_i+y_(W-i). For i=r,
  q'_r-2d=x-k+a+9b-10v.
If x!=9, both outgoing carries from x coincide: a=v. Equality holds exactly for x=k+9(a-b), i.e. x is the other symbol in the class {d,d+9}, provided 1<=d<=8. If x=9 and k!=9, then v=b, and equality would require x-k+a-b=0, impossible since its sign is positive for k<9 and negative for k>9. If k=9 then a=b, and x!=9, so equality is impossible. At k=0 or18 the only possible other symbol would be x=9, already excluded.

For interior d, extend outward inductively. At each already absorbed q_i in the two-symbol class, its low and mirrored outgoing carries are the same bit c_(i+1), determined by which symbol it is. Its low output is d+c_i-c_(i+1). The paired high output comes from q_(i-1) and has incoming c_(i+1). Therefore
  q'_i-2d=q_(i-1)-k+c_i+9b-10v_i,
where v_i is the high outgoing carry from q_(i-1). If q_(i-1)!=9, v_i=c_i; equality iff q_(i-1) belongs to {d,d+9}. If q_(i-1)=9, v_i=c_(i+1). For b=0 the difference is 9-k+c_i-10c_(i+1), strictly positive if c_(i+1)=0 and strictly negative if it is 1 (1<=k<=8); for b=1 the difference is 18-k+c_i-10c_(i+1), with the same strict signs for 10<=k<=17. Thus 9 cannot pass. Exactly h successive positions absorb; if h<r, the first failure is index r-h, proving radius r+1-h. If h=r, all interior pair sums are 2d. Actual growth forces the head symbol d+9 (head d<=8 cannot overflow); y_0=d-1 and final digit 1, so q'_0=d!=2d. Hence r'=1, also the stated formula. This verifies the true leading and terminal digits, not just a formal infinite row.

## 3. Constructive arbitrary-rank gain AND stock replenishment in two physical clocks

For m>=1, integer multiplier j>=2, set R=jm, W=9R, M_t=10^t-1, U_t=M_t/9. Construct the actual W-digit numeral
  n = 9^m 4^(W-2m) 8^m   (MSD first)
    = 4U_W + 5U_m*10^(W-m) + 4U_m.
Its full symmetric q word is 17^m 8^(W-2m) 17^m. The source end digits differ, so n is nonpal. The q word lies in the two-symbol class {8,17}, and its head is 17. Physical G absorbs all m halo columns; the next q word is exactly
  [8] ++ 16^(W-1) ++ [8].
The stock increases by 2m-1 from W-2m to W-1, with true width W+1. F(n) is nonpal by overflow criterion q_0!=11. The following physical clock is flat (head 8 and inlet at most 1), and has carry since q=16 in the interior. Hence F^2(n) is nonpal by the original flat criterion. Its exact value is
  F^2(n)=16U_(W+1)-8(1+10^W)=16U_W+8*10^W-8.
Because W/R=9, M_R divides U_W and 10^W-1. This gives actual rank-R divisibility.

Source divisibility: M_m divides U_W since W/m=9j and M_m divides the added two bands jointly since 10^(W-m)=1 mod M_m and 9U_m=M_m. Modulo M_R, baseline 4U_W vanishes and the remainder is
  U_m*(5*10^(R-m)+4).
This is strictly between 0 and M_R. Indeed U_m<10^m/9 gives a bound (5*10^R+4*10^m)/9 < M_R for R>=2m>=2. Thus M_R does not divide n. Furthermore
  F(n) mod M_R = (10^m-10^(R-m)) mod M_R
because raw q has baseline 8U_W and extra 9U_m*(1+10^(W-m)). So M_m divides F(n) for all j, and when j>2 the larger rank is born on the second clock, not the first.

Different-geometry exact coalescence: start from the all-4 word of width W and insert any collection of disjoint low-half bands of lengths positive multiples of m, including [0,m); set low digits in each band to 8 and their reflected high digits to 9. Positions/gaps are arbitrary (not required to be multiples of m). All other digits remain 4. Each band pair contributes 9*l/m*U_m modulo M_m because 10*U_m=U_m mod M_m. Thus the actual source retains rank m. All q symbols are still 8 or17, with head17; the first growing output has exactly the same q word regardless of independent band placements and lengths, by the full-halo absorption proof. Hence all these distinct actual numerals coalesce exactly at F^2, with identical true width and safety. This is a two-clock different-geometry macro (first outputs are same-next aliases), not a permitted choice of alternate futures after coalescence.

## 4. Decisive exact obstruction to iterating the full-halo macro

Full absorption erases every placement degree of freedom. Indeed the actual F^2(n) has LSD-first digits 8,6,7^(W-2),9, from the physical carry scan of [8]16^(W-1)[8]. Thus its q word is
  [17,13] ++ 14^(W-3) ++ [13,17].
The next actual clock grows and is nonpal since q_0=17!=11. Direct evaluation gives
  F^3(n)=14U_(W+1)+3(1+10^W)-(10+10^(W-1)).
Consequently
  F^3(n) mod M_R = (10-10^(R-1)) mod M_R,
which is nonzero for every R>=3. This failure is independent of all the nonuniform source band positions and lengths. No full-halo iteration can use them to repair the next rank loss. The exception R=2 merely retains the factor for this additional clock, not all-time. The physically valid stock gain therefore must be used with partial halos leaving active signed defects outside the absorbed region. Next target: coordinate those retained defects modulo the desired new rank, then arrange another actual G halo absorption after the intervening flat clocks. The exact law gives a necessary accounting of replenishment: while s>=3, total stock change = -G + 2*sum_G(h) - 2*sum_flat([a!=b]); this must be nonnegative on a regenerative macro. No width-density argument or finite-cap grid.

## Verification

Independent exact Python integer replay central_stock.py: 39,992 random extreme edges plus small literal controls, total 40,350. halo.py: 18,699 actual edges in all 19 bulk values, including 6,186 genuine radius retreats; 108 parameter pairs and two distinct-layout constructions per pair, all coalescence/rank/safety/true-width assertions passed. The universal claims are the above algebra and physical carry proof, not an inference from the replay. Current main README explicitly states unresolved. No local Lean compiler available; this checkpoint does not alter the accepted Lean graph. P196 remains open.
