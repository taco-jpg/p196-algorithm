# Forward stride-switch alternating-charge compatibility (2027-01-02)

This complements the Run24 paired G-port pump without changing its fixed exterior. It is an all-width necessary algebraic condition on a specific forward same-next reembedding, not a recurrence or Lychrel existence proof.

## Exact physical reduction

Let an actual positive-rank retained state be Z=(10^u+1)J, J>0 with true decimal width h and canonical low-first digits d_i. Assume this multiplication is carry-free: d_i+d_(i-u)<=9 at every position, with d zero off its true support. Then Z has true width K=h+u, and its actual full reflected raw column tape is

    q_i = p_i + p_(i-u),       p_i=d_i+d_(h-1-i),

where p_i=0 off [0,h). This follows by reflecting the actual convolution about K-1. It does not assume that an overloaded multiplication is carry-free merely because its numerical factor is retained.

Suppose one proposes an actual same-fold representative N of Z at that same true width K in a new even negative stride r, with a signed integration mask e satisfying the cyclic conditions

    t_j = sum_{i ≡ j (mod r)} digit_i(N)
        = 9+10e_j-e_(j-1),
    e_j = e_(K-2-j)                       (indices modulo r).

These are explicit physical and mask hypotheses, as in the Run24 family. The same-fold equality has its ordinary original meaning: equal actual raw tapes at equal true widths give identical literal step outputs. No arbitrary digit split is asserted feasible.

Write P_j=sum_{i ≡ j (mod r)}p_i. Reflection pairs residue j with b=K-1-j modulo r; hence the folded q sum is t_j+t_b. By the signed mask symmetry, e_b=e_(j-1) and e_(b-1)=e_j. Therefore the necessary cyclic equation is

    P_j+P_(j-u) = 18+9(e_j+e_(j-1)).

## Alternating cycle compatibility

Let u be odd, r even, and g be an odd common divisor with r=n*g, u=t*g, so n is even. Set sigma(j)=(-1)^j, Q_j=sigma(j)P_j, E_j=sigma(j)e_j. The cyclic equation gives

    Q_j-Q_(j-u) = 18 sigma(j) + 9(E_j-E_(j-1)).

Sum over the complete r/g-index cycle j, j+g, ..., j+(n-1)g. The two Q sums are equal by r-periodicity and the fact that u is a multiple of g; the sigma sum vanishes because g is odd and n even. Thus the alternating mask charges on every adjacent residue class agree:

    B_j = sum_{a=0}^{n-1} (-1)^(j+ag)e_(j+ag)
    B_j = B_(j-1).

This is an exact integer identity, not merely a numeric residue at base 10.

## Selected Run24 mask consequence

For r=14+8k, k>=1, the selected Run24 mask has e=1 at 1 and 5+4a (0<=a<k), then their reflections about r-4. These are 2(k+1) distinct odd positions: the left positions end at 4k+1, four below the central index 5+4k, and reflection preserves oddness. The other e's are zero. Thus B_j is the negative of the count of selected spikes in class j. The compatibility requires equal counts in all g residue classes. They partition [0,r), so g divides 2(k+1). Also g divides r=14+8k, hence g divides r-4*2(k+1)=6. Because g is odd, g=1 or 3.

In particular the successive same-congruence Run24 stride choice r=u+7 (old negative stride s=u-1, next s+8) cannot use this carry-free forward reembedding if 7 divides u: its common divisor 7 violates the restriction. A forever +8-only ladder with these same hypotheses must encounter that forbidden sector within seven links (u increases by 8, congruent to 1 modulo 7). This is a restriction on the proposed ladder, not every Lychrel trajectory. For an actual Run24-width target K=3r-2 this adjacent-family reembedding also requires h=K-u=2u+19, so it is not an immediate short-overlap step.

The argument does not apply to a changed mask total/symmetry, general carryful multiplication, an unequal-width alias, another stride choice, or later forward roles. It does not supply a nonempty physical digit split or regenerate the author's rootless fixed cap.

## Verification

[ForwardStrideCharge.lean](ForwardStrideCharge.lean), exact blob `b15a146b4a747f290a8ddfc290ffb01324f3e149`, formalizes the cyclic algebra and selected divisor restriction: `charge_neighbour_equal` and `run24_common_divisor`. The physical reduction above, including the explicit true-width and signed-mask hypothesis, is a paper argument; the Lean theorem takes that cyclic equation as an explicit hypothesis, and the selected total via its exact finite residue-cycle count. Strict Lean 4.19.0 compilation and official lean4checker replay both passed on the exact source (git hash-object checked). Both endpoints use only propext and Quot.sound. No sorry, admit, native_decide, numeric horizon scan, or changed reverse-and-add definition.

This new charge obstruction is independent of the Run24 fixed exterior rejection. A different actual source-linked growing return still must be constructed.
