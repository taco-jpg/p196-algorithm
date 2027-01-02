# Pal-nine → Pal-one → Pal-four → Pal-nine role relay

For every h>=7 define ordinary palindromes (digit powers mean repetitions)

    P9  = 996 3^h     699
    P1  = 18657 3^(h−2) 75681
    P4  = 4889475 3^(h−5) 5749884
    P9b = 9204882 6^(h−4) 2884029.

In the original reverse-and-add operation f there are three actual,
safe coalescences, each with the same physical folded word:

    f^2(10 P9)  ~ 10 P1    (width +2, GG)
    f^4(10 P1)  ~ 10 P4    (width +1, FFFG)
    f^3(10 P4)  ~ 10 P9b   (width +1, FFG)

where ~ means identical actual next integers. All intervening rows,
alternative sources, and common next integers are nonpalindromic.
Equivalently there is a **directed** original nine-clock safe path
f^9(11 P9)=11 P9b with four digits of actual growth, starting from one
positive finite integer for each h. For j=h−7, the source has width
j+15 and endpoint width j+19. Each row is an exact repeated-digit
word, proved using genuine padded decimal block reversal and literal
width guards. No abstract carry or virtual palindrome is substituted.

This is NOT recursive: the new Pal-nine cap 9204882 is different from
996; the central stock changes from digit 3 to 6 and shortens. The
next corresponding GG/pal-quotient macro at that new cap does not
return a palindromic quotient (asymmetric carries across a 9 tie).
No repeated rank growth or infinite safe component is established.

The earlier dense Pal-six precursor leading to a literal palindrome
was rejected and is NOT a safe edge into this component. In particular
never continue through that Bad row to infer connectivity.

## Proof

PalNineRoleRelay.lean imports the existing verified
../compressed-rank-relay/CompressedRankBridge.lean. It proves exact
literal repeated-digit normalization/reversal, all affine
source and reflected balances, every adjacent actual clock,
explicit source widths, and nonpalindromicity. The final
actual_full_relay theorem is the one-source nine-clock result.
The root independently compiled this exact source with Lean 4.19.0
and the official lean4checker; all nine printed endpoints depend
only on propext and Quot.sound, with no sorry/admit/native_decide.

check.js independently checks 44 values of h, 792 original clocks,
1232 safe row checks and 132 full folded alias identities using exact
BigInt. This is a sanity check, not the all-parameter Lean proof.

The general proof uses j=h−6 for the first two relays, and j=h−7
for the full directed relay. A coherent choice of j is explicit in
the final theorem. The compressed arithmetic dependency is imported
through its own theorem directory on LEAN_PATH, alongside the
ordinary project modules.
