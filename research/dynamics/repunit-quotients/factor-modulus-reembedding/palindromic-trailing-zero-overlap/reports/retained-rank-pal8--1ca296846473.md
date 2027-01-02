# Retained large trailing rank: Pal(5,6,5) to multi-stock Pal8
Exact finite relay, not all-time recurrence. F(n)=n+rev(n), ordinary decimal reversal; use F/G for flat/growing when describing clock.

For u≥5 put n=u−5, k=u−1, w=u−2. Start N0=10^u times the palindrome 5^u 6^(2u−2) 5^u. The existing general-palette overlap relay (b=6,w=u−2) proves two true safe clocks F,G to N2, same-fold as 10P6, where P6=1^k 23 4^k 6^(k−1) 4^k 32 1^k. Both N2 and its alias have width 5u−1. Instead use M=10^k Q1, Q1=1 2^k 35 6^(k−2) 55 6^(k−2) 53 2^k 1, palindrome of length4u. So trailing rank falls by just one. Write a digit polynomial low-first, x formal. The exact polynomial equality (1+x)P6=(1+x^k)Q1 follows by multiplying both sides by 1−x and comparing integer coefficients with exponents affine in n. Explicit endpoint polynomials:
* (1−x)P6=1+x^k+x^(k+1)+x^(k+2)+2x^(2k+2)−2x^(3k+1)−x^(4k+1)−x^(4k+2)−x^(4k+3)−x^(5k+3).
* (1−x)Q1=1+x+x^(k+1)+2x^(k+2)+x^(k+3)−x^(2k+1)+x^(2k+3)−x^(3k+1)−2x^(3k+2)−x^(3k+3)−x^(4k+3)−x^(4k+4).
Thus raw folds are identical, including true center, and M's first true successor is N2's.

The following literal rows start from M, then five actual clocks FFFFG:
```
1 2^(n+4) 35 6^(n+2) 55 6^(n+2) 53 2^(n+4) 1 0^(n+4)
1 2^(n+3) 357 8^(n+2) 91 3^(n+2) 0 8^(n+3) 753 2^(n+3) 1
2 4^(n+3) 715 7^(n+3) 1 6^(n+2) 28 7^(n+2) 506 4^(n+3) 2
4 8^(n+2) 9321 5^(n+3) 4 3^(n+1) 246 5^(n+2) 023 8^(n+3) 4
9 7^(n+3) 642 1^(n+3) 85 6^n 592 1^(n+1) 01478 7^(n+1) 68
184 5^(n+1) 63831 2^(n+1) 481 3^n 173 2^(n+1) 13946 5^(n+1) 47
```
These are all genuine normalized decimal words. Exact uniform proof: represent 9 times word value as a polynomial in X=10^n. Start F=0; append literal S of length j by F←10^j F+9 value(S); append repeated d^(n+c) by F←10^c X F+d(10^c X−1). Reflect a segment list and reverse each literal to evaluate actual reversal. The attached checker verifies polynomial coefficient equality for each row plus its reversal to the next row (not interpolation). Rows 0..4 have width5u−1, row5 width5u. Nonpalindromicity: row0 endpoints1,0; row1 remove equal outer1, 2-run, 357 vs reversed753, then compare 9 versus still-8; row2 remove equal outer2 and equal 4-run, then 7 vs 6; row3 remove equal endpoint4 and shorter 8-run, then 9 vs 8; row4 endpoints9,8; row5 endpoints1,7.

Finally let L=84 5^(n+1) 64831 2^(n+1), C=381 3^n 183 and P8=L C rev(L), true palindrome of length5u−1. The same scaled integer polynomial method checks F(row5)=F(10P8)=11P8. This is a same-width same-fold equality: if two symmetric digit-sum lists over 0..18 represent the same base10 value, their difference is symmetric over −18..18, with outer coefficient divisible10; nonzero ±10 is impossible since its leading magnitude dominates all lesser terms (each ≤18), so strip equal outer pairs inductively. Center included. The alias is nonpal (8 vs0). Original orbit N0,N1,N2,row1,...,row5 is therefore seven actual safe clocks, and gives a Pal8 coalescent continuation. Its bulk includes three genuinely distinct scalars5,2,3 and fixed collars. No claim of closure or an indefinitely repeatable relay; in fact the outer ordinary Pal8 stock can fail later and contact/repair remains open.

The dependency-free checker additionally evaluates literal BigInt reversal and full fold equality for u=5..85, all81 seven-clock packets. The polynomial assertions prove the identities for arbitrary n≥0 independently of that finite diagnostic range. Source: retained-rank-pal8.js. The two-clock prior b6 relay is in the adjacent pal-trailingzero-overlap checkpoint.
