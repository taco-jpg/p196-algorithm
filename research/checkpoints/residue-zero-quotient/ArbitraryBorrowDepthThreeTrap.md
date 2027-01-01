# Unbounded exact depth-three traps for quotient-99 inverse selectors

Status: analytic all-width obstruction, not Lychrel existence. No bounded-width scan, and no alteration of reverse-and-add. This is an independent obstruction to choosing numeric/lexicographic extreme solutions of the exact fixed-borrow interval chains. It also gives a family of false witnesses to unbounded target width with bounded-depth prehistory. The paper proof below is not a Lean kernel receipt.

## Notation and elementary width facts

Let F(n)=n+reverse10(n), for a positive integer with its true decimal digits. A parent of a target of width L has width L or L-1, because n<F(n)<2*10^width(n). Write q_i=a_i+a_(w-1-i) for the symmetric raw pair sums of a width-w parent, least significant first. Its target is exactly sum_i q_i*10^i, independently of the splits. For any fixed width the symmetric vector q in [0,18]^w representing a target is unique: subtract two such vectors. The outer difference a is divisible by 10 and bounded by 18. If nonzero, |a|=10 and its two outer contributions have magnitude 10*(10^(w-1)+1), exceeding the maximum interior magnitude 18*sum_(i=1)^(w-2)10^i=2*(10^(w-1)-10). Hence a=0; strip both ends and divide by 10. The singleton/empty cases are immediate.

A flat step (same output width as parent) with outer raw sum q_0 has q_0<=9 and target last digit q_0 and first digit q_0 or q_0+1 (and q_0>=1). A growth step has q_0>=9, target first digit 1, last digit q_0 mod 10, and second digit (q_0+c) mod 10 for some c in {0,1}. In particular a target starting with 1 and ending in 6 can have a shorter parent only if its second digit is 6 or 7. A target starting with 1 and ending in 0 can have a shorter parent only if its second digit is 0 or 1. These statements account for actual widths and both outer carries.

## The unbounded family

For j>=0 set K=4j, L=K+4 and let
  p_a = [a][a+2] 0^K [9-a][7-a],  1<=a<=7,
where brackets are single decimal digits and the power denotes concatenated zeros. Set T_j=F(p_4). Every p_a has raw vector [7,11,0^K,11,7] and hence the same image. T_0=8217; for j>=1, T_j=81 0^(K-1) 117. All p_a and T_j are nonpalindromic (unequal actual end digits). All are multiples of 99.

In fact these are ALL multiple-of-99 parents of T_j. Its first digit 8 rules out growth from shorter width. Symmetric raw-vector uniqueness forces the indicated stock and the pair sums a+d=7, b+c=11. The alternating digit sum of a b 0^K c d is 2(a-b)+4. It is even and between -12 and 14, hence divisibility by 11 forces it to be zero. Thus b=a+2 and p_a as above. Digit sum is 18 so divisibility by 9 is automatic. This proof includes j=0.

## Both extremes fail inside the same fixed-borrow fiber

Let W=L-2 and m=p_a/99. Since p_a=(11a+2)(10^(K+2)-1)+99, its quotient is
  m=(11a+2)*sum_(i=0)^(K/2)100^i+1.
For 1<=a<=6 its quotient has repeated two-digit block (11a+2), except that the low block is incremented by one. The true padded top two quotient digits are both zero. Its lag-two subtraction borrows beta_(i+1)=[m_i+beta_i>m_(i-2)], beta_0=0, are exactly beta_1=beta_2=1, followed by zeros, including the final borrow. Indeed both low quotient digits are positive; at the next units digit the decrease by one cancels the incoming borrow, and subsequent lag-two comparisons are equal (or to zero top digits), with no borrow. When K=0 the next digit is already the padded zero and the same conclusion holds. Thus the fixed reflected internal borrow word is 11 followed by zeros (in increasing borrow-index order), and e=0 for all six. For a=7 the low quotient block is 80, giving beta_1=0, beta_2=1, beta_3=1, all subsequent borrows zero. It is in a different fixed-borrow fiber.

Consequently the first fiber is precisely the chain p_1,...,p_6. The numerical and quotient-lexicographic minimum and maximum of it are p_1 and p_6; the full all-borrow fiber has extrema p_1 and p_7. Every one of these extrema has **no positive decimal parent**, even outside the multiple-of-99 sector:
* p_1 starts 13 and ends 6; neither the flat nor the growth head condition permits a parent.
* For p_6 the head is 6 and last digit 1; a flat parent is impossible, and a shorter parent would require leading 1.
* For p_7 the leading digit is 7 and the trailing digit is 0, also impossible under either width.

More generally, among p_a only p_4 can have any parent at all. For a>1, flat requires a=(7-a) or (8-a), so a=4. For a=1 the growth second-digit obstruction above applies.

This is an exact infinite family where even computing both extremal solutions of every fixed-borrow interval chain is insufficient for preserving prehistory: the only extendible member of the first fiber is an interior point. The second fiber's singleton is ancestorless.

## Exact upper bound on the safe ancestry depth

Every multiple-of-99 prehistory of T_j has at most three genuine edges, even if arbitrary nonsector parents are allowed after its first sector parent.

The first parent in the sector must be p_4 if the history is to continue. It starts 46 and ends 53. Any parent u must have the same true width, outer raw q_0=3 and q_1=15: the low second digit 5 permits q_1=5 or 15, but the carry into the high outer digit forces 15. Write u=a b ... c d. Then a+d=3, b+c=15 and b,c>=6. To continue backwards, a=1,d=2 is incompatible with the growth second-digit condition (b must be 2 or 3), and a=3,d=0 cannot have a parent. Thus a=2,d=1. For a parent of u, the low outer raw sum is 1 (no growth possible), and its next raw sum is c or c+10. The former cannot supply the required high outer carry except when c=9 and the next carry is 1, in which case b=0, impossible. The latter gives b=c or c+1. Since b+c=15, necessarily b=8,c=7. Hence any extendible u begins 28 and ends 71.

A parent v of such a u has same width, outer raw sums 1 and 17 (7 cannot generate the needed carry into the high outer digit). This forces v to begin 18 or 19 and end 0. No such positive integer has a parent: a flat step cannot end 0, and a growth step ending 0 must begin 10 or 11. Thus the inverse chain stops. This upper bound does not depend on the interior stock, and applies to all carry-consistent splits. There is no implicit fixed-borrow hypothesis beyond the characterization of the first sector fiber.

## Matching safe history at every width, including the true center

Construct S_j of length 2j by concatenating j two-digit blocks, alternating 72,27,72,27,..., starting with 72. Define
  v_j = 19 S_j reverse_word(S_j) 80.
All digits, including the reflected center, are actual digits. This has width L and is divisible by 99: the digit sum is 18(j+1) and its alternating digit sum vanishes (mirror-identical interior, outer differences 1 and 1 with opposite signs).

The raw vector of v_j has outer sums 1,17 and a half-stock with successive two-pair blocks (14,4),(4,14),(14,4),..., mirrored across the center. For a raw sum 14 its outgoing carry is always 1; for 4 it is always 0. For each body pair the two incoming carries sum to 1: the adjacent raw sums on the two sides of that pair have opposite high/low status, treating the outer q=17 as high and the innermost reflected raw sum as the actual neighbor. The paired output sum is therefore 2q+1-20*[q=14]=9. The first body raw sum is 14 when j>0 (or the next mirrored 17 when j=0). Hence u_j=F(v_j) begins 28 and ends 71, and has raw vector [3,15,9^K,15,3]. Its lower raw 15 starts carry 1, which the entire stock of nines transmits unchanged, giving F(u_j)=46 0^K 53=p_4. All four numbers v_j,u_j,p_4,T_j have distinct end digits, so the chain consists entirely of nonpalindromes; divisibility by 99 is preserved by true reversal and addition. The third predecessor v_j has no parent even outside the sector, as proved above. Thus the maximum sector-safe prehistory depth is **exactly 3 for every j**.

All three inverse edges preserve width. In particular, arbitrarily large T_j are not reachable by safe histories from any fixed finite set of smaller sector roots. Allowing arbitrary depths but varying the root width would not repair this specific family.

## Direct forward check, all widths

This is not a surviving orbit. For K>=4,
  T_j = 81*10^(K+2)+117,
  F(T_j)=1521*10^(K+1)+135,
  F^2(T_j)=6831*10^(K+1)+1386
           =6831 0^(K-3) 1386,
which is a genuine palindrome. For j=0 the exact orbit is 8217 -> 15345 -> 69696. The intermediate is nonpalindromic. Thus the exhibited width-unbounded safe histories have exactly five further clocks from v_j to a palindrome, not arbitrary depths.

## Consequence for the intended selector

Reject numeric or quotient-lexicographic extremal selection as a sufficient recursive-cover policy, even when run independently for every admissible borrow word. A prospective preclosed language must rule out depth-three traps, preserve interior feasible points when necessary, and prove uniform bounded root width. Strict descent of n along selected inverse edges is valid but by itself gives no uniform bound on the terminal root widths; this family has unbounded terminal widths. The missing theorem remains an explicit unbounded preclosed safe language with all nonroot members possessing a genuine safe predecessor in the language and all roots in a fixed finite set. No such language or all-time positive invariant is established here.
