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
