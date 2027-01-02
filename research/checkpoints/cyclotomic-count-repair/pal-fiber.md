# Actual palindrome-quotient fiber of the cyclotomic repair

Let k≥2, m≥2, Z=10^k, Y=Z³, M=(3m+3)k. In the published CyclotomicCountRepair define F=11(Z−1)[(Z²+1)R_(m+1)(Y)−Z²]. For 2≤c≤8, 1≤s<c, c+s≤9, let C be the base-Z palindrome with block coefficient list
```
[c,c−s,c] ++ [c+s,c,c+s]^(m−1) ++ [c,c−s,c].
```
Then U=((Z−1)/9)C is a literal decimal palindrome of width M: each coefficient is a single nonzero digit repeated k times. The positive source A=9U=(Z−1)C has true width M+1 and its actual next is exactly the published F. Thus all A, the original repair source N, and W belong to one actual safe component. In particular A_(4,2)=2A_(2,1), and these two sources share the exact same next. This is a genuine doubling same-next gauge, not a multiplication arrow.

## Original arithmetic
The normalized low-to-high words of A are
```
lo=[Z−c,s−1,Z−s,Z−s−1,s−1,Z−s]
mid=[Z−1,s−1,Z−s]^(m−2)
hi=[s−1,s,Z−s]
cap=c−1 (one decimal digit).
```
All noncap blocks have width k. The multiplication by Z−1 is the signed block difference C_{i−1}−C_i with one-bit borrow; this gives the displayed normalized word. Reversal and addition use the width-k block rule from CyclotomicCountRepair with factor10 due to cap width1.
For m=2, nine blocks consume the exact carry tape
```
c−1,11−s,s,s,11−s,s−1,10−s,10−s,s−1,11−c.
```
For m≥3, the six-block prefix ends at carry10; each of the m−3 full middle periods returns the carry via 10→11−s→s−1→10. The six-block suffix has carry tape 10→11−s→s−1→10−s→10−s→s−1→11−c. Final cap is (c−1)+(11−c)=10, precisely the two-digit Fspec cap. This reproduces every Fspec block in the published source, with no approximate width or carry assertion.

The source A has residue 100−c modulo100. Its putative palindrome double would have an even residue, but actual common next F ends89; hence A is nonpalindromic. F's safety is the previously proved safe_F. All numeral words use true nonzero leading cap, and original SafeComponent Connected follows by two genuine safe edges.

Doubling is also proved literally by a second carry trace with factor1 (two equal A21 word inputs): low prefix carry0→1→0→1→1→0→1; middle loop1→1→0→1; high suffix1→0→0→1. The final cap doubles1 plus carry1 to3, exactly A42.

The exact original Lean module CyclotomicPalFiber uses parameter k=r+3, so k=2 is analytic/literal only. Endpoints step_AS, widths_AS, safe_AS, connected_fiber, double_literal, doubling_same_next are strict original arithmetic. Independent literal checker PASS 2,736 cases, 171 doubling identities, 1,190,160 decimal columns (k=2..10,m=2..20, all legal c,s), of which 304 cases k=2. This provides a new useful family of amplitude-doubling count-gauge inputs in the *same* repaired component, but no actual rank or count-return has yet been proved. No all-time or Lychrel conclusion follows.
