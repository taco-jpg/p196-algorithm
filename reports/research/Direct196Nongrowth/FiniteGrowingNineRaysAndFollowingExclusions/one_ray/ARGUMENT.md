# Finite growing matched-nine ray obstruction

Status: PRELIMINARY_MATHEMATICAL_ARGUMENT_AND_INCOMPLETE_LEAN_STATEMENT.
No Lean compilation, kernel admission, or global P196 conclusion is claimed.

## Exact target

theorem growing_matched_nine_ray_impossible
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N + 1) k)
    (hGrow : carry m N = 1)
    (hMap : ∀ r, r < N → nextColumns m N r = k r)
    (hi : i < N)
    (hM : m i = 9) (hK : k i = 9)
    (hLow : carry m i = 0)
    (hBackM : backCarry m N i = 1)
    (hBackK : backCarry k (N + 1) i = 1) : False


The fourteen explicit arguments preserve the same finite M and K words, their widths, the growing M-to-K map, and all five local conditions. No future-palindrome premise is used.

## Finite propagation proof

For a current index j<N satisfying M_j=K_j=9, lowM_j=0, backM_j=backK_j=1, the reflected carry recurrence and binary bounds imply backM_(j+1)=backK_(j+1)=1. The low carry recurrence gives lowM_(j+1)=0.

If j+1<N, the growing-column identity at j+1 is
K_(j+1)+10 backM_j = outputM_(j+1)+M_j+backM_(j+1).
It reduces to K_(j+1)=outputM_(j+1), hence K_(j+1)<=9. The reflected recurrence for K at j+1, whose incoming reflected carry is 1 and whose next reflected carry is at most 1, forces K_(j+1)=9. Since lowM_(j+1)=0 and M_(j+1)<=18, the output-column equation then forces M_(j+1)=9.

All five local conditions therefore propagate at every index from i through N-1. At N-1 the reflected M recurrence forces backM_N=1, whereas backM_N=carryM_0=0 by definition. This is a finite contradiction; no infinite-word assumption or finite-window realization is used.

## Intended application and remaining attachment

The exact high matched full27 source a3064cbc439725be8601bd4925090e40067cc930 supplies, on its F7=17,F8=1 arm, M8=M9=9 and K8=13,K9=9 together with the same growing M-to-K map and admissible widths. The attachment must derive lowM9=0,backM9=backK9=1 from the SAME retained branch before applying this lemma at i=9. Direct386 is checking those ports and prior overlap; Root370 owns this generic proof. Until the attachment and compilation are complete, F7=17=>F8=0 remains a candidate only.

## Recovery

Continue by implementing ordinary finite induction in a Foundation-only Lean module and a full fourteen-argument imported audit. The accepted Foundation source is 8a865176625283648a8a20dd2411ed77670eb0a2. Reuse its carry bounds, folded carry transition, output bounds, column equation and growing interior identity. Do not replay older DATA producers or claim source review as native verification.
