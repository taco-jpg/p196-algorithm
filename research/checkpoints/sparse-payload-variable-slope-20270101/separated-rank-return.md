# No immediate flat reset into a larger separated repunit cap
2027-01-02. Scoped necessary obstruction, not an all-time decimal result. This follows the post-contact exact scalar factor arithmetic in this checkpoint (post-contact-fold.py, commit c37ad602d3e472dad607d520f5250d11f0ec1dd4), but does not duplicate its nested positive-factor construction. The old rank must be retained by the actual next state; no claim about a rank-losing step.

Write M_e=10^e−1, U_e=M_e/9. Let n>0 be a literal post-contact source of width at least 2e+1, with M_e dividing both n and y=step(n)=n+reverse10(n).

## Adjacent strictly separated reset is impossible for e>=4

Suppose M_(e+1) divides y and y has true width strictly less than 2(e+1). Since width never decreases, both n and y have exact width 2e+1 and the step is flat. By gcd(M_e,M_(e+1))=9 (Euclid for decimal repunits), y=A M_(e+1) with A=c U_e for an integer c>0. The physical separated cap has width e: y=(A−1)10^(e+1)+(10^(e+1)−1−(A−1)), so A≤10^e. Since 10U_e>10^e for e>=2, c≤9. The true normalized target is
  c^(e−1) (c−1) | 9 | (9−c)^(e−1) (10−c),
where exponents denote repeated digits and c=1 gives a final digit9 and positive top digit1. Its endpoints are c and 10−c.

For a flat source, let r_i be its actual symmetric raw reflected digit sum and let a,b be incoming low and outgoing high binary carries; c',d be outgoing low and incoming high binary carries. If the observed target digits in that pair are low l, high h, then
  r_i+a=l+10c',   r_i+d=h+10b,
hence, with δ=h−l,
  10c'+d=δ+a+10b.
The new state is (c',d). At the real outside a=b=0, the lack of top overflow forces r_0<=9; therefore the low outgoing c'=0 too, so δ is 0 or1. Here δ=2c−10 even, so c=5.

For c=5, the exterior difference word starts 0 and then has e−2 successive ones before a final0. At e>=5, the prefix 0,1,1,1 is fatal: carry states are uniquely 00→00→01→11, and the third 1 would require 10c'+d=12. All these are actual ordinary cells before the true center. Consequently there is no flat predecessor at all, independent of old factor.

At e=4 the target is 555494445 and the complete cap difference word is 0,1,1,0. The physical flat inverse ports are 00→00→01→11→11. The exterior raw sum is r0=5, since low output5 and outside low carry0. The actual source has odd width9, central output digit9 and incoming/outgoing carries1, so its central digit m satisfies 2m+1=9+10, giving m=9 (raw center18). In residue0 mod4, the actual source digits at exponents0,4,8 therefore sum to r0+m=14. The other residues each have exactly two source digits, sum at most18. Reduction modulo 9999 gives a positive representative
  14+10s1+100s2+1000s3 <= 19994 < 2*9999.
It cannot be 9999 because units4 !=9. Hence the old source is not divisible by M4, contradiction.

The scope e>=4 is sharp for this one-clock reset: e=3 has the literal safe example
  n=5494500=5500*999,
  reverse10(n)=54945,
  y=5549445=5555*999=555*9999.
Both n and y have true width7, are nonpalindromic, y retains the old rank3, and acquires the new strictly separated rank4 (width7<8). No later orbit or recurrence is asserted. In particular this small exception does not apply to the delayed nested family e=2s+6>=6.

## Wider jumps: a repeated-block flat obstruction

Let r>e, g=gcd(e,r)>=2, t=e/g>=3. Suppose the target has both M_e and M_r factors, true width exactly r+e (cap exactly e, a strictly separated new rank), and an actual **flat** antecedent of that width. The old factor and new factor imply
  y=A M_r, A=c (10^e−1)/(10^g−1).
This quotient consists of t repetitions of the padded g-digit block c. Since y has physical cap width e, A−1 has true width e. Thus c has exactly g digits (leading digit nonzero), and 1<=c<=10^g−1. Indeed a shorter c leaves the highest repeated block padded with leading zeroes, whereas c>=10^g would give A>=10^e−1+(10^e−1)/(10^g−1)>10^e, contrary to the cap bound.

The actual target is the high cap A−1, a run of r−e nines, and the e-digit complement of A−1 in the low cap. Write the digits of c in high-to-low order d0..d_(g−1). For opposite cap pairs, the observed difference δ_i is the sum of the corresponding high and low-index digits of A−1 minus9.

* If c ends in zero, the low cap endpoint is0 (complement of the units9 of A−1). The outside difference therefore equals the first digit d0 of A−1. If subtract1 changes this first digit (notably c a power of ten), the first digit of the **first repeated block** is still unchanged, since t>=3; so this δ0=d0. Flat compatibility requires d0=1. At i=g, the first digit of the second block is1 and the opposite cap digit is the units0 of the penultimate block, unaffected by the subtract1 in the final block. Thus δ_g=-8. No possible binary state has 10c'+d=−8+a+10b: its right side belongs to {-8,-7,2,3} and its left side belongs to {0,1,10,11}. Impossible.
* If c has nonzero units, only the very last digit of the last block is reduced by subtract1. The outside and final cap differences are δ0=d0+d_(g−1)−10, while the interior repeated block-end differences are d0+d_(g−1)−9=δ0+1. A flat outside requires δ0∈{0,1}. If δ0=1, an interior difference2 is impossible from any binary state (right side {2,3,12,13}). Therefore δ0=0 and all interior repeated-block seam symbols are1. Let w be the common middle g−2 difference word of each repeated block; it may be empty. Before the last cap pair, because t>=3 and e>=3g, there is an actual observed exterior prefix
     0 w 1 1 w 1 1.
  For the binary inverse relation, a fixed δ edge is a partial injection: given the next state, the value a+10b is fixed and uniquely specifies the previous state. Therefore the action of the complete word w is also injective, even if partially defined. A double difference1 can occur only as 00→01→11. The opening0 takes00→00. To pass both repeated-block seams, the first copy of w must take00→00 and its second copy must take11→00, contradicting injection. No center assumption or finite rank scan is involved.

This proves that the specified larger separated target cannot have *any* flat antecedent. It leaves true growing predecessors (possible for some higher jumps), caps of different widths, changes to the old factor and later rank regain untreated. The adjacent e>=4 result above additionally excludes growth by its physical width condition.

## Verification and scope

The accompanying SeparatedRankReturn.lean formalizes the exact binary inverse difference relation, partial path injectivity, the forbidden prefix and repeated-seam word, the e=4 actual center charge arithmetic conditional on the digit adapter, the scalar coefficient bound and e=3 literal padded reversal arithmetic. It is a local finite/arithmetic certificate; the original decimal fold/width/gcd adapter is explicitly the paper proof above. No claim of a complete original-semantics theorem in Lean or a Lychrel seed. **Independently kernel-verified local arithmetic.** The initial exact draft blob 9cdeed7c8ea82297918a3e364d255a177b661619 failed strict Lean 4.19.0 only at cap_coefficient_bound (unsupported by_contra tactic). The explicit by_cases replacement preserves its statement. Corrected source blob 94e8c5654ad4534d7c2b2a0bb3e3fbe2deae9fc0, main commit 23bce993df408dfde53e7af751d1f4c0f826e028, passed strict warnings-as-errors compile and official lean4checker replay, both exit 0; all 12 endpoints use only standard axioms or none.

Independent exact JavaScript arithmetic controls (not a seed or rank scan) verified that all 19 digit differences in [-9,9] have injective partial transitions over the four binary ports, the double-one transfer is unique 00->11, δ2 and δ−8 have no edges, and prefix 0,1,1,1 is empty. The actual e4 target uniquely decoded to raw [5,4,14,13], final port11, true center9 and lane0 sum14; the representative bound19994 was checked. The e3 original BigInt reversal and both factor/nonpal guards passed exactly.
