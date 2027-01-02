# Exact pal rank-swap and FFG growth edge

This packet provides finite actual safe connections, including two different trailing ranks, in the undirected graph of original decimal reverse-add on nonpalindromic sources. It does not establish an unbounded connected component or an all-time orbit.

## Repdigit4 family

For integers k≥3, m≥k+3, let Q0=4(10^m−1)/9, P_k=(1+10^k)Q0, P_1=11Q0. Both P_k and P_1 are literal decimal palindromes: the individual products have at most two overlapping copies of digit4, hence no carries. Set

- A=10P_k (trailing rank1),
- B=10^k P_1 (trailing rank k).

Both are actual positive nonpalindromes (leading digit4, units0), of width L=m+k+1, and both have the same exact next integer
f(A)=11P_k=(1+10^k)P_1=f(B).
This uses only the original reversal, which drops the trailing zero block and leaves the palindromic P_k or P_1.

Set a=k−1≥2, b=m−k−1≥2. A bar over a word means reflection, and r^s means s copies of the raw sum r. The full symmetric raw digit-sum words at the three successive actual input rows are exactly

S = [4] 8^a [12] 16^b [12] 8^a [4],

U = [8] 16^(a−1) [17,5] 14^b [5,17] 16^(a−1) [8],

W = [17,13] 14^(a−2) [15,12,9] 10^(b−2) [9,12,15] 14^(a−2) [13,17].

Here S follows immediately from the four overlapping repdigit4 copies (shifts0,1,k,k+1). For each of the first two sums, every raw digit is strict (not9), and its symmetric carry profile C is exactly its threshold bit [raw≥10]. With no overflow, the full raw word of the normalized output at index i is

q′_i = 2q_i −20C_i + C_(i−1)+C_(i+1),

using zero outside the ends. Applying this formula to S and U gives the stated U and W, including both center parities. The first two clocks are F because their outer raw sums are4 and8, with final carry0. Both have actual positive carry somewhere, so their normalized outputs are not palindromes: equality of every mirrored digit in a width-preserving normalized symmetric raw sum would force all carry bits zero, by the mirrored carry equations starting from the two ends. The next clock is G, because W begins/ends17. Its carry tape is all1: W≥9 and the outer raw sum17 initiates carry. This actual third output has leading1 and units7, hence is nonpalindromic and has width L+1.

The all1 growth carry is palindromic, so the third output has the same full folded raw word as 10Q8, where Q8=W−9 digitwise, i.e.

Q8 = 84 5^(k−3) 630 1^(m−k−3) 036 5^(k−3) 48.

For explicit algebra, if V=W+(x−10)D is the normalized G output digit polynomial and D its outgoing carry polynomial, D symmetric implies V+rev(V)=(1+x)(W−9D). This is precisely the full mirrored sum polynomial for 10Q8, with the genuine new width. The target Q8 is a literal palindrome; 10Q8 is nonpalindromic because its units0 and head8. Thus A, B and 10Q8 lie in a common safe undirected component via the three actual clocks and equal next at the two final representatives. Width has increased by one, but the target is not a known source of the same family at a larger parameter.

## Odd-rank swap in the separate Pal5 relay

For odd u≥5, let P5 be the literal palindrome 5^u 6^(2u−2) 5^u from the verified Pal5 trailing-rank relay. Its digit polynomial is (1+x)R with R a literal palindromic digit word: divide by 1+x by recurrence r_i=P5_i−r_(i−1), starting r_(−1)=0. The quotient has length4u−3, every even index digit5, and every odd index digit0 in the outer runs or1 in the inner run. The final extra coefficient is0, and the quotient is palindromic by reciprocity (or directly by this digit description). Thus 11R=P5 numerically.

As u is odd, every pair of overlapping digits in R and 10^u R uses an even-index5 and an odd-index0 or1, so their sum≤6. Therefore A_u=(1+10^u)R is also literal palindromic, with no carries. The two actual nonpalindromic sources 10^u P5 and 10A_u have equal next integer (1+10^u)P5, and both have width5u−2. This is a rank-u to rank-1 safe component edge, not a rank leap in numeric width. The existing Pal5 relay supplies its further original safe clocks; this note makes no new claim about recursive rank drift.

The standalone checker independently validates the literal numerals, carry profiles, true widths, actual nonpalindromicity and common-next equalities at 80 representative (k,m) pairs, plus 11 odd-u swaps. The formulas and carry arguments above prove the arbitrary parameters. No Lean kernel certificate or all-time solution is claimed.