# Fixed-family first-hit width flux and exact inverse weighting (2027-01-01)

Status: exact arithmetic paper proof and symbolic negative control; not a Lean/kernel receipt, not an existence proof. Original step, orbit, palindrome, canonical digits and true center are unchanged. No width/time scan, new branch or PR. Repo README still reports unresolved. Existing Lean references: `lean/P196/Foundations/LychrelDigitSums.lean`, `lean/P196/DecimalInverseFibers/AllPredecessors/DecodedFiber.lean`, `lean/P196/DecimalInverseFibers/WidthBoundaries/PalindromeImage.lean`, `lean/P196/CompleteFiberParity/CrossWidth.lean`, `lean/P196/CrossWidthCollisionStates/Classification.lean`. Reuse their original bad-branch and exact inverse arithmetic, not a new definition of the conjecture.

## 1. Exact first-hit width = first all-low width

Let S be any fixed finite set of positive *nonpalindromic* integers, initially of one width d. Write q(n) for the full mirrored coefficient array, units first, with 0<=q_i<=18, q_0>0, q_i=q_(L-1-i), even self-center if odd L. Its ordinary successor is V(q)=sum q_i*10^i, and its next profile is the true canonical q(V(q)). Let Low(q) mean every q_i<=9.

The checked original palindrome criterion says that a palindromic output comes either from Low (no overflow) or from the exceptional growth profile q_0=11, q_i in {0,11}. In the latter case every output digit lies in {0,1,2}, including overflow 1, so the output profile is Low. Low itself gives a palindrome one clock later at the same width.

For a fixed initial n in S, if s is the first Low age, no palindrome can occur at any positive age r<s: the preceding profile would be Low or exceptional, the latter making the profile at r Low. Initial n is nonpalindromic. Thus the first palindrome is at s if that row is already palindromic, otherwise s+1, at the same width in either case. Conversely any first palindrome gives a first Low no later than that palindrome. In particular the eventual-hit roots partition exactly by their first Low width, with no extra exceptional sink family.

## 2. Exact width-cut transfer (not a bounded-horizon approximation)

On a flat clock the current outer coefficient a=q_0 satisfies a+c_(L-1)<=9, the units digit is a, and the new head is 2a+c_(L-1)>=2a. This also holds for one-digit inputs (the digit contributes twice). Starting from a>=1, five consecutive flat clocks are impossible: after four, the head is >=16. Hence, from every real width-L entrance profile, there is either a first Low at that width or a unique next-width entry after at most four flat clocks followed by one growth clock. Width is nondecreasing and increases by exactly one on growth.

Define A_L(q)=1 if a Low is encountered before the next growth, including the entry itself. Otherwise define T_L(q) as the actual profile immediately after that growth. Do not absorb a Low on the growth output at width L; it belongs to L+1. These maps inspect the complete real profile, including the true center, with exact carries; the constant four is a theorem for *every* width. Every q is realizable by choosing high-side digit min(9,q_i), low-side q_i minus it, and halving the even center. For L>d, it suffices to use the exact width-L growth image profiles E_L, not all words with leading digit 1.

Let m_d(q)=#{n in S:q(n)=q}. For L>=d define
  D_L = sum_{q:A_L(q)=1} m_L(q),
  m_(L+1)(r) = sum_{q:A_L(q)=0, T_L(q)=r} m_L(q).
All m are nonnegative integers. Induction partitions the original root labels among the classes entering each width before any first Low; equal profiles arriving at different ordinary ages are aggregated, because future positive-time integers coincide. The absorbing event is a profile event and the first-hit width identity above justifies this even when an exceptional output is already palindromic. No root label occurs twice in a width layer or in two losses.

With M_L=sum_q m_L(q), M_d=|S| and M_(L+1)=M_L-D_L. Consequently the exact all-time number of first-hit roots is
  H(S) = sum_{L=d}^infinity D_L = |S| - inf_{L>=d} M_L.
The integer sequence M_L is nonincreasing, and eventually constant (not with an asserted effective stabilization width). A surviving root at every width comes from the SAME fixed S: finite decreasing sets of live root labels have intersection of cardinality inf M_L. Every root in that intersection is an actual finite positive Lychrel number. Conversely every such seed in S contributes to that intersection.

## 3. Exact inverse multiplicity at each cut

For a given canonical target integer y, and chosen source width L in {width(y),width(y)-1}, let a_i and b_i be the target digits at the two columns i and L-1-i (exclude the overflow 1 if growing). From current ports l=c_i, h=c_(L-i), set u=c_(i+1), v=c_(L-1-i). The equality of the two source coefficients gives
  10u+v = b_i-a_i+10h+l.
The only allowed right sides are 0,1,10,11, uniquely determining the pair (u,v); recover q_i=a_i+10u-l in [0,18]. Check outer positivity and initial (l,h)=(0,g) with growth g=width(y)-L, and the genuine terminal: equal carries when no center remains, or q_center=a_center+10h-l even and in [0,18] at odd center. Thus each fixed-width target has at most one source profile. This is the exact decoder principle already present in the repository; distinct digit splits are not distinct profiles.

For a profile r of width L+1, enumerate the actual target integers y of profile r and leading digit 1. Decode the width-L growth parents. From their profiles decode zero through four *flat* predecessors in the same manner (enumerating each physical split of the intermediate profile), retaining only paths with no Low at width L. Deduplicate profiles and paths; the deterministic forward width-cut map and unique number of flats imply a source profile can contribute at only one depth. Restrict to actual entry profiles E_L when L>d. For A_L inverse, start at an all-low profile at width L, invert zero through four flats, retaining the earlier non-Low profiles. The first-Low depth is unique. This gives the exact sums above by inverse genealogy without merging different initial-root weights.

A direct alternative for flat profile inversion is to use r_i=2q_i+l+v-10(u+h), v=(r_i-l) mod 2, q_i=(r_i-l-v)/2+5(u+h), then try u in {0,1} with both genuine carry equations and the true terminal. The two options can coexist only at r_i=9 from opposite ports (0,1) or (1,0). Width and carry choices are not independent random variables.

The number of digit realizations of a raw inner mirrored pair q is 1+min(q,18-q), and the odd center has one realization. The exterior excludes high-side zero; counts are q for 1<=q<=9 and 19-q for 10<=q<=18. For a restricted S, count only its actual allowed digit splits, excluding time-zero palindromes. Complete-fibre parity for all positive integers is NOT parity of these fixed-root weights after several width cuts.

## 4. Sufficient finite-family global counting certificate

A nonnegative integer capacity family C_L(q) would suffice if
  C_d(q) >= m_d(q),
  C_(L+1)(r) >= sum_{q:A_L(q)=0,T_L(q)=r} C_L(q),
  sum_{L>=d} sum_{q:A_L(q)=1} C_L(q) < |S|.
The inequalities are exact over the original width transfers, and induction yields the strict global upper bound on H(S). This is a precise unresolved analytic target, not a certificate: no C and S satisfying the last inequality were found. In particular a summable sequence of integer loss upper bounds necessarily vanishes past some finite width; a geometric majorant <1 eventually likewise forces exact zero leakage, not merely a small ratio. One must establish such vanishing for the selected root ancestry, not for ambient profiles alone. A width-local bad/entry ratio cannot be multiplied through time without proving distribution control.

## 5. Fixed 12-digit counterexample to unweighted sink counting

Take one fixed finite S: all 12-digit numbers with first digit 9, last digit 1, and each of the five other mirrored pairs summing to 10,11,12 or 13. For each pair there are respectively 9,8,7,6 splits, so |S|=30^5=24,300,000. All roots are nonpalindromic. Their raw profiles p have p_0=p_11=10 and all coefficients in [10,13]. Normalization has carry 1 after every column, true width 13, units 0, leading 1, and inner digits d_i=p_i-9 in {1,2,3,4}. Thus y is nonpalindromic, its new profile r is Low, and every one of the 24,300,000 seeds first hits exactly at ordinary age 2 and width 13.

There are exactly 4^5=1024 distinct source profiles. They yield exactly 1024 distinct first palindromes, not merely at most that many: r_0=1 and r_i=p_i+p_(i-1)-18 for 1<=i<=11 by the original symmetry p_(12-i)=p_(i-1). Hence r recovers p recursively from p_0=10. The second actual step is carry-free, so its palindrome digits are exactly r, proving distinct endpoints. Each terminal receives exactly the weight product of (19-p_i) over the five independent inner pairs. Their total is 30^5. No scanning or probability argument is used.

This control refutes inference of an unhit seed from a count of distinct first-palindrome sinks smaller than |S|, even with exact width/carry information and massive coalescence. It also shows why the ambient class of bad growth entrances is not a summably small absolute budget: the same construction at each even width gives 4^(L/2-1) distinct genuine growth entrances that hit one clock later (this varying-width statement is an obstruction only, not an existence argument).

## 6. Exact remaining obstacle and next direction

The width-cut flux is an all-time disjoint counting identity and gives the correct inverse transport problem. It does not close: original local inverse multiplicities and Bad classification alone supply neither a fixed-family capacity with summable total loss below |S| nor a persistent nonzero width flux. A successful next step would derive an ancestry-dependent capacity from positional carry constraints, perhaps a divisor or valuation filtration on the weighted entry vectors, which is stable under *the entire* exact cut transfer and zero on first-low entrances. The known complete-fibre parity theorem cannot simply be substituted: ancestral weights are restricted to S, and both chronological and cross-width collisions can change them.

No proof of decimal Lychrel existence or literal196, no change to original Lean definitions, and no kernel check for these new paper statements. No Lean executable available in the current runtime.
