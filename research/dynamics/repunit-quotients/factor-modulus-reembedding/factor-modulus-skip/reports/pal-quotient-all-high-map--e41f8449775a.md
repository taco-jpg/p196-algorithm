# Exact arbitrary high pal quotient two-clock map

This is an algebraic actual reverse-add result, not a Lean module or an infinite proof. Write original n=11A where A is a true m≥3 digit decimal palindrome, all digits5..8, P=10^m. Put B=2A−(P−1), a palindrome with odd digits b_i=2a_i−9 in {1,3,5,7}. Let b=b_0 be its common endpoint.

Multiplication by11 gives raw coefficients a_0, a_0+a_1,…, a_(m−2)+a_(m−1), a_(m−1). All internal sums≥10, outer digits≤8. Actual n width m+1, endpoints d+1,d, so nonpal. Reversing the normalized convolution changes its value by −99W where W is the reverse-ordered carry word. Here W=(P/10−1)/9. Thus original n′=F(n)=11A′ with

 A′=2A−P/10+1=9P/10+B.

This has actual m+1 digits 1 | (b−1) | remainder of B; since B pal, R(A′)=10B−9. Actual n′ width m+2, so genuine first G.

For B adjacent sums s_j=b_(j−1)+b_j, let e_j=1 if s_j≥10 else0. These binary digits form a palindrome E of length m−1, padded as necessary. Define δ=1 iff first adjacent sum b_0+b_1=10 and second sum b_1+b_2<10, else0. In the multiplication 11A′, all unchanged adjacent B sums are even, strictly away from9, hence their carries exactly e_j. The modified high pair (b−1)+b_1 can lose its carry only in the stated δ case (raw9 with incoming0). New leading pair 1+(b−1)=b≤7 never carries. The reverse-ordered carry tape is exactly W′=10E−10δ. Actual n′′=F(n′)=11A″ where

 A″=A′+R(A′)−9W′
    =11B−90E+9P/10−9+90δ.

The value C=11B−90E is a **literal palindrome** of length m+1 with endpoint b, interior digits f(s_j)=s_j−9e_j (all1..8). If δ=0, adding9 in its second-high position carries once into the leading digit, and subtracting9 from its units borrows once from the tens. Thus A″ is a literal pal quotient with endpoint b+1, second/penultimate f(s_1)−1, and unchanged internal f(s_j). Its width m+1, n′′ width m+2: genuine second F.

**Safe guards.** n′ palindrome would force A′−R(A′)=−9W′, or W′=B−P/10−1. W′ divisible10, so b>1 impossible. For b=1, RHS has all internal digits of B odd, whereas W′ has only digits0/1; equality would force all B digits1 and hence W′=0, but RHS=(10^(m−1)−1)/9−1>0 for m≥3. Thus n′ never pal. For δ=0, n′′=11A″ is pal iff multiplication has no carries, i.e. iff every adjacent digit sum of A″≤9. At least one adjacent sum≥10 is an exact nonpal guard. Therefore every source satisfying δ=0 and this guard gives three safe displayed original rows and a pal quotient return, with true width growth1. Arbitrary pal payload permitted, no periodic assumption.

The checker tests all literal high pal input words of lengths3..9, plus length10/15/20/30/60/100 samples; both clocks and formula, exact W′ reversal identity, palindrome property when δ=0, and exact final safety guard. No all-time palette closure claimed. All-high repeated iteration is obstructed at endpoints; separate scoped p3 and scalar temporal cap tests found no stationary connector.
