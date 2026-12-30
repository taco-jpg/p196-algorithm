# Checked mathematical checkpoint: 5 of 9 two-clock overflow-palindrome prefix cylinders excluded on actual196

24 new theorem declarations in candidate `P196.DigitCarry.PrefixCylinderAncestry`. Exact source blob `2023f030656d2bcfd9d59011297d9c9a6ed1f600` SHA256 `95c731165859feffda3e58083bf61bdf16e7fb4cc1f367f11ce2da6cb10dd805`.
Original source dependencies pinned to organized main 6e62269ce52805b2d07a16b969c8595e7e585d03 plus nine earlier independently verified candidate modules in adjacent exact sources. No persistent refs, branches, PRs or main mutation.

## Mathematical result

The first five pair-coefficients of a two-clock flat/overflow palindrome precursor are forced by the first carry bits c0=c1=0,c2=1; by reflected carry equality the exact column equation is 2*q_i + c_i + c_(i+2) = 20*c_(i+1) + 11*((c_i+c_(i+2))%2). Nonnegative q_i exclude 101 in the carry bits. For width>=6 this leaves NINE candidate prefix cylinders. This is necessary classification, not a claim every candidate physically realizable.

Define an exact local inverse-prefix overapproximation using original q/c/output equations. At flat clocks high mirror output is from the same symmetric source coefficient; at growth clocks it is delayed one source pair. Each genuine physical transition is proved to belong to the enumerator with arbitrary width and prefix length (<=source width). In particular growth with outer target10 is retained (source outer9, lower carry0, higher carry1); this exceptional case must not be discarded.

Five cylinders have no eight-step ancestry under even this overapproximation, irrespective of all inner digits, center closure or safe-history choices:
[5,10,5,5,10],
[5,10,5,5,15],
[5,15,9,15,5],
[5,15,15,5,0],
[5,15,15,5,5].
Exact list layer certificate sizes 5->27->20->35->32->17->16->12->0. The finite certificate checks an abstract prefix relation with proved original-arithmetic simulation, not finite enumeration of orbit lengths or widths. Every list is checked using kernel decide only, no native_decide. Width lower bounds ensure actual196 at t>=18 has >=5 digits even eight clocks earlier. At t<18 the original checked no-palindrome-through100 excludes the purported t+2 palindrome.

Main exact endpoint: `actual196_two_clock_growth_palindrome_surviving_cylinder`: on actual196 at any age t, width>=6, if the next two clocks are flat then overflow and the second output is palindromic, the canonical precursor has one of exactly FOUR remaining necessary outer cylinders:
[5,10,5,0,0],
[5,10,5,0,5],
[5,15,9,9,9],
[5,15,9,9,15].
No assumption on remaining digit length, center closure, inner pattern, or prior palindrome time. Other surviving cylinders do NOT imply a palindrome or a genuine ancestor; they merely are not eliminated by this finite prefix relation. Earlier proof excluded the complete (5,10,5,0*,5,10,5) profile, which lies inside the first two surviving cylinders. The result does NOT exclude all growth first hits, the no-growth first hits, or prove 196 Lychrel.

## Actual verification
Strict Lean4.19.0 warning-as-error compile exit0. Official lean4checker pinned e11f65c651edd58d68ba260015d2bfde5102cd7f replay exit0. Independently imported 24-endpoint axiom audit exit0 and only propext, Classical.choice, Quot.sound. All 22 local source/olean dependency pairs unchanged across replay. No sorry/admit/native_decide. Exact new and previous source Git blobs and logs are retained, no full-main build or publication claimed.

    export PATH=/workspace/shared/p196-toolchain/lean-4.19.0-linux/bin:$PATH
    export LEAN_PATH=.
    lean -j1 -DwarningAsError=true -o P196/DigitCarry/PrefixCylinderAncestry.olean P196/DigitCarry/PrefixCylinderAncestry.lean
    /workspace/shared/p196-toolchain/lean4checker/.lake/build/bin/lean4checker P196.DigitCarry.PrefixCylinderAncestry
    lean -j1 -DwarningAsError=true PrefixCylinderAncestryAudit.lean

Candidate dependencies:
09df04fa80bce53d43855a5cf489a539ff859e6e P196/DigitCarry/EntireGrowth11Ancestry.lean
b0cd518ddb8355234f2269da57941951521e419b P196/DigitCarry/ExampleFamilyExclusion.lean
a1c8688fdb01a1d7460535a60a4b43cff88014ea P196/DigitCarry/FifthClockFibers.lean
482544cc76d4a8713f76d11ac6d20f2227655113 P196/DigitCarry/Growth11Fibers.lean
3a8b65ea3b8817bcb3557b37cd812ba3d0199cbb P196/DigitCarry/GrowthAncestry.lean
1880a77a9ab334de9daf1509d11338b5046ef5c1 P196/DigitCarry/ParityBalance.lean
2023f030656d2bcfd9d59011297d9c9a6ed1f600 P196/DigitCarry/PrefixCylinderAncestry.lean
8db5a004793dc3beedc1f3d681169f2a2b5fb038 P196/DigitCarry/RemainingGrowth11Edge.lean
2f67b6601a0b6ae02862a27be42b335806fd47df P196/DigitCarry/ThirdClockAncestry.lean
19e1384962da3679830bdf4c1d364283af791f9c P196/DigitCarry/TwoClockParity.lean
