# Exact centered complementary-stock merger and 18-stock birth (2027-01-01)

Status: unrestricted paper derivation, executable original integer regression. No new Lean kernel verification; no existence witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged. Reviewed main foundations blob 8a865176625283648a8a20dd2411ed77670eb0a2, [affine-run checkpoint](../affine-run-existence-20261231/README.md) blob 66ad84aefb47ecf4e51fba825def85b58aa57e96, [zero-stock contraction](../zero-stock-backward-contraction-20270101/README.md) blob bec2a97f65cb9c40253404d2e6c40ce3130204cc, double-growth checkpoint, current issue summaries #506/#555 and recent commits headed by df5d4b4684ea274064aec73a86152875dfaa6653. This is a forward constructive stock merger with independent stocks, not a lower-bound search. Repository-wide novelty not certified.

## 1. Exact center transfer with an opposite-carry stock

Use the actual padded central word M of width m>0, P=10^m, S=M+rev_m(M). Suppose a surrounding raw q=9 stock is traversed with opposite low/high carry bits l,b=1-l. Because q=9 preserves carry on each side, the central output must satisfy b=floor((S+l)/P). This is possible iff S!=P-1: l=1 when S<=P-2, l=0 when S>=P. The literal remaining center is S+l-bP on a flat clock. On a growth clock, when the surviving stock is aligned with the shifted high digit, the remaining padded center is 9l*P+S+l-bP, of width m+1. This accounts for the true high-side stock digit 9l; it is not a fictitious central coefficient.

For G, if the original center begins with an outer pair whose raw sum is not 9, the newly exposed outer pair cannot sum to 9: l=0 requires its units digit 9, hence source raw sum 9; l=1 requires units 0, again raw sum 9. Hence a G clock cannot by itself absorb a new non-9 centered defect into the opposite-carry stock. Also the first original stock pair is lost at the outer seam unless the immediately preceding high emitted digit is 9l. A following flat clock can absorb newly created defects. The construction below tracks both seam loss and stock gain exactly.

## 2. Independent-stock GF merger theorem

Notation: a folded row [q0,q1,...;c] records raw mirrored pair sums from exterior inward and the actual center digit c (or even when none). F means unchanged decimal width, G genuine increase by one. Set

    10<=a<=18, 0<=b<=8, K,J>=1, 0<=c<=4
    A=a-9, B=a+b-9, C=b+10.

Every physical realization of the odd-width row

    [a,b,9^K,14,9^J;c]

has first successor folded row

    [A,B,C,9^(K-1),4,4,9^(J-1),10+2c; even]       (G)

and, if a<=17, second successor

    [2A+d, 2B+1-10(e+d), 2b+e, 9^(K+J), 4c+1; even]  (F)

where e=[B>=10], d=[B>=9]. The three disjoint exact cap regimes B<=8, B=9, B>=10 give (e,d)=(0,0),(0,1),(1,1), respectively. When a=18 the second clock is G, not F; no second-row formula above is asserted in that regime.

All three GF states are nonpalindromic. The seed and F output have odd raw pair sums (the q=9 stock). The G output has a particular unequal pair with literal digits 0 and 4 at the first displayed raw q=4, even when K=J=1.

Proof: In the source, low carry after a,b is zero; on the first 9-stock it remains zero and emitted digit is 9. At 14 it becomes 1 with emitted digit 4. On the second stock low carry remains 1, emitted digit zero. The center 2c+1 emits that same digit and returns high carry 0 since c<=4. The second stock high digits are 9, carry 0. At 14 the high digit is 4, carry becomes 1, and the first stock high digits are zero, carry 1. At b the high digit is b+1, carry resets 0; at a high digit a-10, carry 1, giving the actual extra leading 1. The G folded pairing combines the preceding high digit with current low digit, so the cap is (1+a-10, a-10+b+1, b+1+9), the first stock loses one pair, the two q=4 pairs use (0,4) and (4,0), the second stock loses one pair, and the final pair is 9+(2c+1). This proves all lengths including singleton stocks.

For the second clock, low cap carries after A,B,C are 0,e,1. The first remaining 9 stock therefore has low carry 1, the two q=4 pairs have low outputs 5,4 and low carry 0 thereafter, the second 9-stock has low carry 0, and terminal q=10+2c sends carry 1 inward (even-source true-center equality). On the high side, terminal output is 2c+1 with carry 1; the second stock emits zeros, preserving carry 1; the q=4 pairs from inner to outer emit 5,4 with carry zero. The first stock emits nines, preserving carry 0, and C emits b, sending carry 1 toward B. Hence the cap high carries after C,B,A (in high-side traversal) are 1,d,[A+d>=10]. Since a=18 iff A+d>=10 for this domain, exactly a<=17 is flat. Each of the two q=4 pairs becomes q=9, merging the two stocks. The terminal pair becomes 4c+1. Cap arithmetic gives the displayed formula. This derivation uses the actual even center carry, not padding at the original numeral's ends.

## 3. Genuine rank birth and surviving postbirth geometry

For a=15,16,17, b=4, c=2, put D=2A+1, E=2B-19, R=K+J+2. The second output is

    [D,E,9^R;even]

because q2=9 and terminal q=9 both merge with the stock. The original total count of q=9 was K+J; it has strictly increased by two. This is a real merger and rank birth, not merely selecting a same-next representative. The next actual clock is G:

    [D-9,D+E-9,E+9,18^(R-1);9].

Indeed D in {13,15,17} sends low carry 1, E in {1,3,5} resets it, and the entire 9 stock emits nines with carry zero in both directions (true even-center equality). On the high side E emits E, D emits D-10 and produces the extra 1. The last emitted high 9 is the actual new center. The new second pair D+E-9 is odd, proving safety. Thus the stock birth survives another physical clock and becomes a centered 18 stock with independent initial stocks combined into rank K+J+1. No recurrence returning from this centered 18 geometry to a split-9 source has been established.

For a=10,b=0, c=0,1,2 the second row has no q>=10 and hence the next step is a palindrome. For c=3 the next row is [4,6,1,9^(K+J),7;even], then the next step is a palindrome because every q<=9. For c=4, writing H=K+J, exact subsequent rows are

    [4,6,1,9^H,15;even]
    [8,12,3,9^H,11;even]
    [17,4,8,9^H,3;even]
    [8,12,12,17,18^(H-1),12;3].

Each follows by ordinary carry normalization with true center; the first three transitions after birth are flat and the fourth is growth. The first three outputs have an odd folded sum, the fourth has 17. Thus c=4 remains a separate safe sector through six original clocks. These exact finite macro formulas do not assert unbounded survival.

## 4. Verification and decisive obligation

[audit.js](audit.js), commit 8549c75d098e25b865e6611bab12298d0e04cd12, was executed before publication: 12,150 actual source cases, 10,800 GF cases, 1,350 GG branches verified for the exact first row and second width only, 90 strict +2 stock births and next G checked, 120 terminating center-sector cases and 30 six-clock surviving center-sector cases. Tests include K=1,J=1 and independent lengths up to K=100,J=23. The unrestricted proof is the carry derivation, not these tests. An initial regression exposed and corrected an off-by-one in the c=4 fourth postbirth row (H-1, not H); corrected version passed. No Lean executable located in the local environment; no kernel claim. Serotine not used to avoid displacing agents.

Next decisive obligation: a genuine forward return from the centered 18 stock (especially the three explicit cap branches) to an odd split-9 row with increased total stock, or a closed alternate physical geometry with inductively safe contact. This is the missing all-time step. The cap and stock geometry cannot be reset by merely choosing another inverse representative. DecimalLychrelExistence remains open.
