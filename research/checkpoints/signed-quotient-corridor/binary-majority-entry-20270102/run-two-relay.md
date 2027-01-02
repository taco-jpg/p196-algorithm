# Binary-majority entry: exact nonuniform run-two G/F quotient relay and next-flat obstruction

2027-01-02 UTC. Original decimal reverse-add, continuing the real rooted [binary-majority entry](README.md) d9f84ab951a3987d6b5a5e74177f39fd9894897d. Paper proof of all-gap identities and safety, selected exact integer replay, local arithmetic-only Lean source. No all-time witness.

## Scope and original signed carry notation

Use the existing even-width binary provider of length m, with reflected p_0=p_(m-1)=0 and p_1=p_(m-2)=1. It reaches 11H after five actual clocks FFFGF, with H literal palindrome, h_0=h_(m-1)=6 and interior h_i=4p_i+7(p_(i-1)+p_(i+1))-9*majority(p_(i-1),p_i,p_(i+1)). All displayed digits in this note are **least significant first**. For a quotient A of length n whose product 11A has its normal true width n+1, let actual multiplication carry c_(i+1)=floor((a_i+a_(i-1)+c_i)/10), a_(-1)=c_0=0. Its reversed carry k_i=c_(n-i) gives the exact quotient update
  f(11A)/11 = A+R_n(A)-9 K, K=sum k_i 10^i.
Normalize the signed coefficients a_i+a_(n-1-i)-9k_i using b_0=0, b_(i+1)=floor((raw_i+b_i)/10), output digit raw_i+b_i-10b_(i+1). In virtual width n, the mirror compensation is T_i=b_i+b_(n-i), as in the existing corridor. This uses actual multiplication carry and actual width, including a true growth if b_n=1. In particular **do not** compute high-to-low multiplication carries from an unreflected nonpal quotient.

## 1. A nonnegative-T positive all-gap entry

Restrict p to 0·11·0^g1·11···0^gr·11·0, r>=1, palindromic gap list g_i>=2, sum g_i even so m is even. Require at least one active gap g_i=2 (A_i=1; otherwise A_i=0). H has the literal tape 6 · 22 · (7 0^(g_1-2) 7) · 22 · ... · (7 0^(g_r-2) 7) · 22 · 6, with one 22 per two-one run. Only active gaps have adjacent h sums>=10 (77), so 11H is nonpal by the provider's exact criterion; the original first five clocks are all safe.

The actual 11H has width m+1, lead6/unit6, since h_1=h_(m-2)=2 and the top carry into leading6 is zero. Thus the next original clock is genuine G. The reversed multiplication k_i, using literal palindrome H, equals1 exactly at the last2 immediately before an active gap and its first7: the centerward pair77 forces a carry, 7+2=9 transmits it, 2+2 resets it. All other k=0. This argument works for adjacent active gaps because each intervening run is22.

For each gap take the disjoint chunk beginning at the last2 of its preceding run and ending at the first2 of its following run. The signed normalization entering each chunk is zero, and exits zero. For g=2 the raw chunk is [-5,5,14,4], yielding digits5445 and outgoing signed carry tape [-1,0,1,0]. For g>=3 it is [4,14] 0^(g-2) [14,4], yielding 441 0^(g-3) 45 and outgoing tape [0,1,0^(g-2),1,0]. The exterior H prefix [6,2] gives digits25 and initial b=(0,1,0); the last H suffix [2,6] gives 42 and final carry1. Hence exactly
  Q = 25 · product (5445 if g_i=2; 441 0^(g_i-3) 45 otherwise) · 421.
The actual f(11H)=11Q, Q has width n=m+1, actual numeral width m+2 and lead1/unit2, nonpal. Because gap order is reflected, the negative signed carry after the first active-chunk digit reflects to the +1 after the third digit of the mirrored active chunk. These are the only negative carries. Thus **all** T_i>=0, including endpoints and true center, for arbitrary reflected gap lengths. This is a real nonuniform wider successor with signed nonnegative compensation.

## 2. Exact next flat with T identically zero

Put A_0=0 and A_i=[g_i=2], A_r=A_1 by reflection. 11Q has normal width n+1 and its next actual clock is F (lead1/unit2). Q is generally nonpal. Its actual low-to-high multiplication has outgoing carry1 at the FIRST TWO digits of each active chunk: a preceding5 and first5 sum10, the following4 +5+carry gives10, then 4+4+carry=9 resets. All other outgoing multiplication carries are zero. Consequently reversed k_i equals1 at the LAST digit of each reflected active chunk and FIRST digit after it. At the final chunk the next digit is the first suffix digit4.

Reflection of the chunk region uses exactly a one-column shear (fixed prefix length2, suffix length3, total width n): for a chunk of length ell, j=0 reflects to the digit immediately after its mirror chunk; j>=1 reflects to mirror digit ell-j. Thus for active chunk5445 the unsigned raw sums are [8+1+A_prev,9,8,9]; for inactive chunk they are [8+A_prev,9,5,0^(g-3),5,9]. Subtract 9 at the chunk's first position iff the preceding chunk is active, and at its last position iff it is active. At the final suffix, subtract9 at its first position iff the final chunk is active. The exact signed raw tape already lies in [0,9] everywhere, so **no signed normalization carries occur**. The result Q2 is
  37 · product ( (9-8A_prev) 9 8 0       if A_i=1;
                  (8-8A_prev) 9 5 0^(g_i-3) 5 9 otherwise)
     · (8-8A_1) 73.
Here prior index for first chunk is the sentinel A_0=0. In particular Q2 has width n, ends/starts3 and second digit7 at both ends, T_i=0 everywhere, and f(11Q)=11Q2. This is a true flat, with no hidden quotient overflow. The actual 11Q2 has lead4/unit3 because its high pair 7+3 produces an incoming carry. Hence it is nonpal and its multiplication charge is positive.

## 3. The next forced flat is safe but the protected T resource is lost

The actual next clock of 11Q2 is F since its outer raw sum is7. Its third mirrored raw sum is >=11: if A_1=0 the low next digit from first-chunk8 with preceding7 and carry is6 and the corresponding high digit from the suffix8,7 is at least5; if A_1=1 they are respectively7 and at least7 (suffix0,7). Thus the flat output is nonpal by the original carry-free pal condition.

For the exact next quotient, Q2 has literal outer digits3,7 mirrored. The actual reversed multiplication carries are k_0=1 (high pair3+7), k_(n-2)=1 (low pair3+7) and k_(n-1)=0. Signed normalization therefore has raw units6-9=-3, so b_1=-1. Its penultimate coefficient is14-9=5 and incoming signed b is in [-1,1], so b_(n-1)=0; its top coefficient6 gives no overflow. Consequently
  T_1=b_1+b_(n-1)=-1
for every gap order, without any interior analysis. The precisely selected G,F,F continuation is safe, but exits the nonnegative mirror-compensation class on its last clock. No later recurrence or alternative repick is claimed.

## 4. Different all-width outer-run obstruction

For arbitrary reflected binary p of the existing provider with outer 1-run length at least3 (all interior bits unrestricted), H has literal outer digits6,2,9. At its first actual G quotient update, k0=0, k1=1, giving signed b1=1,b2=-1. The high 9-run (mirror of the low 9-run) starts after h=2; that signed normalization produces outgoing b<=0 because raw 4-9k plus any incoming b<=1 is <=5. Every digit9 in that high run has k=1 (next h9 or h2 gives pair sum>=11). Its signed raw9 with incoming b in [-1,0] resets outgoing b=0. Thus b_(m-2)=0 at the reflected cut and T2=-1. This is exact regardless of the interior, and the actual first G is nonpal as above. This is distinct from the positive run-two class and is not an all-time no-go.

As an additional static observation for binary p with no isolated interior runs (ones and interior zero runs >=2), majority(p neighbors)=p at every interior digit, so H=657 U-(10^(m-1)+1) with U=p/10 pal binary of true width W=m-2. Thus 11H=803·9U-11(10^(W+1)+1), a Pal9 scalar mask plus nonzero outer defects. It has residue5 mod9; consequently no actual common-future component link to the pure residue-zero Pal9 mask sector is possible (doubling mod9 is invertible). This is not a claim about all signed mask carriers.

## Verification and closure gap

Selected literal V8/Node controls: pal gap lists [2], [2,2], [2,4,2], [4,2,4], [2,3,4,3,2], all with even binary width, covering isolated and adjacent active gaps as well as both short and longer inactive gaps. Reconstruct the actual original rooted seed, verify exact FFFGFGFF physical calendar through eighth step, safe rows, literal 11H / 11Q / 11Q2, all actual signed carry masks and T>=0 then T=0 then T1=-1. Also check three structurally chosen even reflected binary words with outer one-runs>=3 (including nonuniform interior) against the independent T2 proof. No parameter grid or extra clock. Executed exact checker result: 66 safe literal rows / 58 original steps. Independent strict Lean 4.19.0 warnings-as-errors compilation and official lean4checker replay both exited 0 for exact RunTwoRelay.lean blob 56ae5be79f3d5ed6e82282ed28bff136197f77e6 (9 local endpoints, standard axioms only or none). The full original arithmetic/word composition above is a paper proof. No all-time existence or later nonnegative-T renewal.
