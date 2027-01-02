# Scaled adjacent and diagonal minus-product component

Let m>=2, P=10^m and M=10P-1. Use the original reverse-add step and ordinary palindrome predicate. The following exact paths have the same safe endpoint:

    9(P-1)M -> (18P-7)M -> (88P+22)M
    M^2 -> 11PM -> (11P+99)M -> (22P+88)M
        -> (44P+66)M -> (88P+22)M

In the language of minus-product components this is
    9 K(m+1,m) ~ K(m+1,m+1).
The component relation is actual: two versus five genuine clocks, every intermediate nonpalindromic. This does **not** imply K(m+1,m)~9K(m+1,m), nor does it prove rank recurrence.

The Lean source uses normalized physical words for m>=3:
- diagonal: [(m+1,1),(m+1,10P-2)]
- first cap: [(m,0),(m,P-11),(3,109)]
- cap A in {11,22,44,88}: [(m,P-(110-A)),(m,1099-11A),(3,10A)]
- scaled adjacent: [(m,9),(m,P-99),(2,89)]
- its first image: [(m,7),(m,P-88),(3,179)].
Words are written low-to-high, all block bounds and true leading precision proved. Exact padded reversals give the original transition identities; the final nonpal criterion uses incompatible last-three digit residue after reversal. The m=2 boundary is separately proved by ordinary kernel decide (not native_decide). General_common/General_safe (Lean identifiers general_common/general_safe) cover all m>=2.

Root independent strict Lean4.19 + official lean4checker PASS all 11 printed endpoints with only propext/Quot.sound. This is a useful finite parameterized safe edge, with unresolved reciprocal scale/rank transport. No existence claim.
