# Divided parity-product safe coalescences: original Lean verification

This module formalizes the exact positive larger-even link from [parity-divided-product-role.md](../factor-modulus-skip/parity-divided-product-role.md). Write `K(a,b)=(10^a−1)(10^b−1)`. For every even a > odd b≥3, set H=10^(a−1), Z=10^(b−1). The true arithmetic values are

    N = K(a,b)/11
    X = 11 H Z − H − Z
    S = 11 Z (H−1)
    Y = (H−1)(11 Z+99).

The verified original paths are

    N → X → Y
    K(a−1,b) → S → Y.

All five displayed actual integers are nonpalindromic, including the common endpoint Y. The source is an exact literal divided product: writing b=2m+1 and a=b+1+2j, its digits are `(90)^m (81)^j 8 (09)^m 1`. The preceding word is palindromic. Repeated two-digit block evaluation and reversal establish the precise width and the factorization, and subsequent cap reversal and a complete low-two-digit/width test establish the nonpalindromic common future.

`ParityProductBridge.lean` exact source SHA `7d571e5bea2bb55823af33e6349724c6135be17a` independently passed hash-matched strict Lean 4.19 with warnings as errors and the official kernel checker (exit 0). Both printed endpoints (`larger_even_bridge` and `larger_even_connected`) use only `propext, Quot.sound`. No modified reversal or folded approximation is used.

This is a genuine original safe-component link from a divided product to a smaller-rank undivided product. Multiplication by 11 is not an asserted component-preserving map, and no unbounded component has been established.

## Complementary smaller-even product

For every a≥b≥2 where b is even, the companion original-definition theorem proves

    step (K(a,b)/11) = step (K(a,b−1))

with both sources and their shared endpoint nonpalindromic, including b=2. This uses the actual palindromic dividend C=(10^b−1)/11, literally `(90)^k9` when b=2k+2, and the verified disjoint-factor reversal. The common endpoint is 11·10^(b−2)(10^a−1).

`SmallerEvenParityBridge.lean` exact SHA `4511688ba531d14eb90fbd65cac944bfbb2070e4` independently passed strict Lean 4.19 and official kernel replay (exit 0). Both endpoints (`smaller_even_bridge`, `smaller_even_connected`) use only `propext, Quot.sound`.

The two identities compose to a genuine fixed-width rank exchange: for a even>b odd≥3 with a≥b+3, the divided sources K(a,b)/11 and K(a−1,b+1)/11 share their second literal iterate through the intermediary K(a−1,b). If a=b+1 they are the same product by symmetry. The total digit width is fixed in this exchange. We do not infer an edge between the *undivided* products, nor an iterative unbounded connection.

## Direct composition of the two actual paths

The exact composed theorem `divided_rank_swap` is now independently replayed in `DividedParityRankSwap.lean` (source SHA `24a0a1d905ac960d13685c27532035da4cfe0dc8`). Strict Lean 4.19 and the official kernel checker both returned exit 0, with only `propext, Quot.sound`. For every nontrivial swap (a even, b odd≥3, a≥b+3), it proves the two actual divided source expressions, literal equality of their two-step original iterates, their original `SafeComponent.Connected` relation, and nonpalindromicity of all five source/intermediate/common states. This formalizes the fixed-width composition stated above without assuming covariance under multiplication by eleven.
