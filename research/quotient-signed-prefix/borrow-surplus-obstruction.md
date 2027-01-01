# Signed quotient prefix transport and unbounded pre-palindrome borrow surplus

Status: rigorous arithmetic derivations; not a proof of decimal Lychrel existence. No new Lean kernel-check claim. Based on the original decimal operation and the verified quotient identity in blob 89749f8e833e7433d126bd0d85cdcec9b0431122.

## 1. Exact polynomial palindrome defect

Let n=9m>0 have actual decimal length L=w+1. Use LSD-first padded quotient digits a_0,...,a_w, a_w=e in {0,1}, and the actual borrow bits b_j in the multiplication-by-9 difference construction, with a_{-1}=b_{-1}=0 and b_w=e. Define A=sum_{j=0}^{w-1} a_j X^j, B=sum_{j=0}^{w-1} b_j X^j, J=1+...+X^{w-1}. A* and B* denote reflection in degree w-1, including zeros. D=sum_{j=0}^w d_j X^j is the true n-digit polynomial; D* reflects in degree w.

The digit construction gives

    d_j = a_{j-1}-a_j-b_{j-1}+10b_j,
    D=(X-1)A+(10-X)B+9e X^w.

Consequently

    K=(D-D*)/(X-1)
      = A+A* - B-10B* + 9e J + 9(B-B*)/(X-1).

Put h_i=sum_{j=0}^i(b_j-b_{w-1-j}) for 0<=i<w. The coefficient of (B-B*)/(X-1) is -h_i. Thus

    K_i = a_i+a_{w-1-i} - b_i - 10b_{w-1-i} + 9(e-h_i)
        = sum_{j=0}^i(d_{w-j}-d_j).

This is an exact signed polynomial identity, not a congruence. For L=1 the polynomial K is zero. For L>=2, n is a palindrome iff every K_i=0, iff every reflected quotient digit sum equals b_i+10b_{w-1-i}+9(h_i-e). The latter implies h_i is in [e-1,e+2]; the allowed interval is narrower depending on the two bits. For example, when both bits are 1, h_i-e is -1 or 0. This improves a digit-sum-only exclusion test. However, it does not supply forward closure.

The signed integer quotient defect m+rev_(w)(m mod 10^w)-11rev_(w)(B(10))-e is exactly K(10)=(n-rev(n))/9. In particular it has no independent arithmetic freedom apart from the original digit asymmetry.

## 2. Exact width-aware transport

For any true n-digit polynomial D (including n not divisible by 9), let S=D+D*, with raw symmetric digits s_j=d_j+d_{L-1-j}. Let c_0=0, c_{j+1}=floor((s_j+c_j)/10), g=c_L, and C=sum_{j=0}^{L-1}c_{j+1} X^j. Then F(n)=n+rev(n) has digit polynomial Z=S+(X-10)C and actual width L+g. For g=0 drop the leading zero coefficient of C; reflect C in degree L+g-2. For g=1 reflect in degree L-1. In both cases (with the empty carry polynomial understood as zero for L=1,g=0),

    K_new=(Z-Z*)/(X-1)
         = -g S + C+10C* -9(C-C*)/(X-1).

The new true width is essential: the -g S term appears on growth, and the reflection degree changes. At a valid new cut i,

    K_new_i = -g s_i + c_{i+1} + 10 c_{L-1+g-i}
             +9 sum_{j=0}^i (c_{j+1}-c_{L-1+g-j}).

This also gives a short all-width exact criterion for a palindrome at the *next* clock. In no growth, K_new=0 iff all c_j=0 (start at i=0, where zero forces both boundary-near bits zero, then induct). Equivalently all s_j<=9. In growth, assume K_new=0 and induct on cuts with carry imbalance zero before the current cut. Write c=c_{i+1}, d=c_{L-i}. The equation at the cut becomes s_i=10c+d. If c=1,d=0 it says s_i=10, which forces both carry-outs 1 by symmetry of the two raw columns. If c=0,d=1 it says s_i=1, which forces both carry-outs 0. Hence c=d at every cut, and s_i is 0 or 11. Conversely if g=1 and all s_i are 0 or 11 then carries reset to 0 or 1 respectively, c=d and every K_new_i=0. This handles actual leading digit and true center, with no approximation of the addition.

These are exact reductions only: the next K depends on the symmetric raw polynomial S, not independently on the previous K.

## 3. Strong obstruction: both signed borrow excursions can be arbitrarily large on reachable states one clock before a palindrome

For every positive even integer r, construct a seed n_r by prescribing the following symmetric raw column sums, in LSD-first order:

    [3,3,3,2,2] ++ 9^r ++ [14] ++ 9^(2r) ++ [0]
      ++ 9^(2r) ++ [14] ++ 9^r ++ [2,2,3,3,3].

Here powers on digit symbols denote repetition, not exponentiation. For each pair in the first half, choose the low digit max(0,s-9) and high digit min(s,9); the central digit is 0. The leading digit is 3, so true width is L=6r+13.

The digit sum of n_r is 13+14+27r=27(r+1), divisible by 9. Because L is odd, its alternating digit sum is the alternating sum over the first half of the pair sums, plus the central digit. For even r both 9-runs cancel, the cap contributes 3-3+3-2+2=3 and the 14 contributes -14. Thus n_r is divisible by 11, hence by 99.

Exact addition, LSD first, gives N_r=F(n_r) with digits

    [3,3,3,2,2] ++ 9^r ++ [4] ++ 0^(2r) ++ [1]
      ++ 9^(2r) ++ [4] ++ 0^r ++ [3,2,3,3,3].

To check this: the first cap and 9-run have carry 0; 14 starts carry 1; the next 9-run outputs zeros; the true central 0 outputs 1 and resets; the following 9-run outputs nines; the second 14 starts carry 1; the final 9-run outputs zeros; the adjacent 2 outputs 3 and resets. No width growth occurs. N_r is nonpalindromic and divisible by 99 (alternating sum doubles for odd width, and digit sum mod 9 doubles). Its mirrored pair sums, including true central doubled digit, are

    [6,6,6,4,5] ++ 9^r ++ [8] ++ 9^(2r) ++ [2]
      ++ 9^(2r) ++ [8] ++ 9^r ++ [5,4,6,6,6].

Every sum is <=9. Therefore F(N_r) is a palindrome, with zero carries.

It remains to compute actual quotient borrow excursions of N_r. Put t_j=a_j-b_j, the multiplication-by-9 carry out of digit j. The true digits satisfy

    d_j=9b_j+t_{j-1}-t_j,  0<=t_j<=8,  t_{-1}=t_w=0.

For k internal digits, let U_k be the sum of the lowest k true n digits and V_(k+1) the sum of the highest k+1 true digits. Telescoping gives

    sum_{j=0}^{k-1} b_j = ceil(U_k/9),
    sum_{j=w-k}^{w-1} b_j = floor(V_(k+1)/9)-e,
    h_(k-1) = ceil(U_k/9)-floor(V_(k+1)/9)+e.

For N_r, e=0 because the leading digit is 3. At k=5+r, U_k=13+9r and V_(k+1)=18, so h_(k-1)=r. At k=6+3r, U_k=17+9r and V_(k+1)=19+18r, so h_(k-1)=-r. Both are valid internal cuts for every positive even r.

Thus the actual signed borrow prefix walk attains both +r and -r, with arbitrarily large r, in an exact reachable multiple of 99 which reaches a palindrome on the next original clock. This disproves forward safety based solely on sufficiently large positive excursions, negative excursions, absolute excursions, or simultaneous excursions in both directions, even restricted to residue-zero reachable states. It does not rule out a correlated invariant coupling the borrow walk to the raw symmetric polynomial, carry transition order, and actual boundary/center data.

## 4. Research consequence

The quotient borrow walk is an exact signed representation of digit-mass asymmetry. Neither the global integer sign (which is nonnegative after a nongrowth step) nor arbitrarily large signed prefix excursions imply that asymmetry survives the next clock. The explicit counterfamily shows why: a long mixed carry stock can leave large asymmetric runs while all next mirrored sums are <=9. Any proposed sufficient invariant must control the next symmetric raw sums, not just current asymmetry. The growth term in section 2 also prevents transporting a fixed-degree signed polynomial without rebasing.

No finite decimal Lychrel seed or all-time forward-invariant language is established here. No Lean compiler was available in this chat environment; these are handwritten proofs, not a kernel-verified new theorem. A separate Python verifier checks examples and the algebraic identities, but is not a substitute for induction.
