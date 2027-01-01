# Affine stock renewal and exact middle-port quotient

**Status: no decimal Lychrel existence certificate.** Exact arithmetic and conditional reasoning, not a new kernel-checked Lean theorem. Original definitions unchanged.

## Physical affine stock loop

Represent a folded raw word by A0 B0^n0 A1 ... Bj^nj A(j+1), with a true optional even central coefficient. Compute the complete symmetric raw column sequence, starting from zero carry, including the genuine final carry and actual next center. For each stock use three representative copies and mark the middle copy. Check equality of its actual entering and exiting low/high/delay ports (overflow fixed, started=true). The corresponding original local Walk is a loop, so it can be repeated independently any number of times, preserving the true initial and terminal conditions and inserting the same number of emitted blocks. Normalize output periodic intervals around disjoint marked loops. This proves the affine stock transition for arbitrary exponents >=3. A template return with componentwise nonnegative total drift and finite intermediate deficits would imply all-time safety by choosing sufficiently large finite stocks. Every row must contain a coefficient >9 and a coefficient outside {0,11}, excluding both original palindrome-producing patterns. Start after the first step if necessary.

## Actual neutral relay

The T0..T3 collars in [Recovery962DualNeutralRelease.lean](../centered-stock-relay/Recovery962DualNeutralRelease.lean) (source blob 15467271e874b781a497853e66a88e1201cf8b21) give the target T0 9^u T1 18^v T2 9^w T3 0^z with actual odd center 0. Exact port-loop replay returns the same collars and true center in 24 steps, actual calendar (FFFG)^6, drift (+6,-6,+6,-3). Minimum cumulative offsets, including the endpoint, are (-1,-6,-1,-3). Thus u,w>=4, v>=9, z>=6 suffice for the three-copy proof throughout. This macro depletes two stocks, so is not an all-time restart.

The exhaustion test retains both nine stocks independently, fixes either or both consumed stocks to exact values 0..12, and recognizes target collars with symbolic markers that cannot match fixed collar positions. For 195 families, cap limit 2000 and at most 2000 phases per family, it found 296603 successful affine phases, 107 target matches, zero alternate exact shape cycles, and no candidate satisfying the nondepleting target filter. Larger fixed counts would still require an actual restart; the filter alone is not sufficient in that case. No claim about arbitrary post-exhaustion behavior.

Symmetry reassembly: rotations, reversals and complements of the verified collars, all four-stock assignments from {0,9,18}, and all actual center choices. 3564 distinct families, 206512 successful affine phases (150 steps, cap limit 320), two shape cycles, both with drift (+6,-6,+6,-3). One is an even-center variant. No positive return.

Generic multi-stock search: 5000 families, 818600 successful affine phases, longest 371, one promotion, no exact shape cycles (500 steps, cap limit 160, at most five stocks). Promotions/drops restart the search at a new admissible seed family, rather than claiming an ordinary physical step.

## Exact middle-port mask quotient

For a folded word with at least K+M pairs, retain its first K and last M pairs, true optional center, and the presence mask of its middle coefficients in five categories: 0; 1..8; 9; 11; 10 or 12..18. Build the finite relation of middle input/output masks and both cut ports by complete reachability in the original carry transducer. Compute genuine exterior overflow from zero initial low carry and the chosen right incoming bit. Compute the real center starting at the middle low-out port, require its high-out carry to match, and handle growth and parity exactly. If an odd width grows, the first emitted suffix pair enters the middle; its category is included. A nonempty forward-closed union of safe classes gives an actual finite-seed all-time proof. Elimination only rules out invariants that are unions of these specific classes.

Complete integer enumeration: (K,M)=(1,1),(2,1),(1,2), with 120384, 2287296, and 2287296 classes. No safe class survives. The synchronous (1,1) calculation takes ten rounds; optimized in-place sweeps for (2,1) and (1,2) take thirteen and ten. The unobserved middle is not treated as independently chosen unrelated carries.

## Reproduction

```sh
g++ -O3 -std=c++17 affine-multistock.cpp -o /tmp/affine-multistock
/tmp/affine-multistock 5000 500 160 5
g++ -O3 -std=c++17 relay-exhaustion.cpp -o /tmp/relay-exhaustion
/tmp/relay-exhaustion 2000 2000 12
g++ -O3 -std=c++17 relay-reassembly.cpp -o /tmp/relay-reassembly
/tmp/relay-reassembly 150 320
g++ -O3 -std=c++17 middle-port-mask.cpp -o /tmp/middle-port-mask
/tmp/middle-port-mask 1 1
/tmp/middle-port-mask 2 1
/tmp/middle-port-mask 1 2
```

The original carry equations were independently compared against 10000 ordinary integer reverse-add steps on random admissible raw words. This is an implementation cross-check, not Lean kernel verification. No passing original all-time checker or unconditional existence endpoint. The remaining target is physical stock birth/reset or a stronger closed invariant, not further repetitions of a depleting macro.
