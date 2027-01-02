# Adjacent minus-factor boundary aliases and a protected N75 alternate cap

**Scope.** Exact safe finite edges, not an unbounded component. In the following, f(n)=n+rev(n) uses actual decimal reversal. Equal complete folded sums imply equal numeric next values. Let r>=5, R=10^r, P=R/10, X=R/100 and M=R-1. Index padded block digits from units.

## Boundary rank reembedding

The boundary source S=55 P M, physical width 2r+1, has complete folded row (ordinary entries) [5,4]9^(r-3)[14], true odd center doubled 8. Its literal next is (550X+55)M.

For A=1..5 and s=5..9, choose arbitrary padded r-digit D satisfying D_0=A+4, D_1=s, D_(r-1)=s-5, and D_i=D_(r-i) for 2<=i<=r-2. Set C=AR+D+1, n=MC. Direct multiplication gives
n=(AR+D-A)R+(R-1-D).
No borrow in D-A since units become 4. Its literal top block is the digit A followed by r digits D-A; bottom r digits are digitwise complement of D. Thus true width 2r+1. Ordinary folded outer sums: A+(5-A)=5; (s-5)+(9-s)=4; all interior sums 9; s+(14-s)=14; the true center digit is 4. This equals the full raw row of S (direct multiplication S=55P·M gives the same row). Both next values equal the stated expression: 55M is the literal palindrome 54 9^(r-2)45 and S appends r-1 zeros, so rev(S)=55M. Sources nonpal since outer sum 5 is odd (paired equal digits would sum even). The next has literal word 55 0^(r-3)494 9^(r-3)45, with second reflected pair 5 and 4 unequal. In particular no palindrome on these edges.

A concrete adjacent-factor subclass: A=1..4, c=9A+5 in {14,23,32,41}, D=(5-A)P-(9A+6). Its padded digits are (4-A)9^(r-3)(9-A)(A+4), fitting s=9-A and the symmetry. Hence C=c(P-1), giving
f(c(P-1)(R-1))=f(S)=55(P+1)(R-1).
This acquires the factor P-1 as a same-width alias; it does not establish width drift or an independent edge to the lower-rank S1 component.

## N75 alternate factor cap and odd palindrome quotient

Put N=75X M, Q=(13X+8)M. For any 1<C<R the product CM has exact padded two-block form (C-1)|(R-C). Thus Q has width 2r, first block D=13X+7 and complementary second block. Its raw half is [3,12]9^(r-4)[6,15]. N has raw half [7,4]9^(r-4)[14,11] from D=75X-1. Reversal of Q is (30X-31)M, giving
W=f(Q)=(43X-23)M.
D_W=43X-24 has first two digits 4,2 and last two 7,6, with middle nines except any padded middle; subtracting from its reflection gives raw half [7,4]9^(r-4)[14,11]. Hence W has exactly N's complete fold, width 2r. Its literal reversal Z=(32X+76)M. Consequently
f(W)=f(Z)=f(N)=(75X+53)M.
These sources have odd ordinary raw entries. The common endpoint also nonpal: it has top block 75X+52 and bottom its complement; outer reflected digits 7,7 match but second reflected pair 5 and 4 differ (for r>=5). This is an exact two-clock safe N75 alternate component using Q, W, Z.

For odd r=2h+5, h>=0, palindromic
p=39(09)^h06960(90)^h93
has width 2r-1. Np=10p has width 2r, and its raw polynomial is (1+x)p (in either reflected indexing orientation). Consecutive digit sums are [3,12]9^(r-4)[6,15] mirrored across the even center, proving exactly f(Np)=11p=W. Thus N75 also has this explicit safe Pal3 ancestor.

No claim of connection to S1(r,gap2), nor to a repeatable rank increase. The separate known N75 forward edge raises rank, but this packet does not bridge its source to S1 at the same rank. Companion JS uses literal BigInt reversal, complete folded rows (including doubled true odd center), actual widths and nonpal tests.
