# Checked mathematical checkpoint: only two of the original nine length-five overflow-palindrome precursor cylinders remain

30 new theorem declarations in candidate `P196.DigitCarry.SurvivingCylinderAncestry`, exact source blob `ff086cfd539ac252a0130b87c8b9d66db0c94097`, SHA256 `fd25e5db77e8494734f3b43537a1aa34de1a39c06f5cda9cf52cf739e6f25fed`. Original dependencies pinned organized-main 6e62269ce52805b2d07a16b969c8595e7e585d03 plus ten earlier independently checked candidate modules. No main mutation or persistent refs.

## Main unconditional width-and-age necessary condition

Previous checked event21457 constrained an actual196 two-clock flat/overflow palindrome precursor at width>=6 to four five-column cylinders. The new theorem `actual196_two_clock_growth_palindrome_two_remaining_five` eliminates two of those four at EVERY canonical width and EVERY age, with no center, interior, or previous nonpalindrome conditions. If the next two clocks are flat then overflow, and actual orbit(t+2) is palindrome, the canonical first five column sums of orbit(t) must be one of:
- [5,10,5,0,0]
- [5,15,9,9,9].

Thus [5,10,5,0,5] and [5,15,9,9,15] are entirely excluded. The stronger theorem `actual196_two_clock_growth_palindrome_all_widths` forces one of only NINE length-eight cylinder candidates (listed in remainingEight). These are necessary only, not asserted to be physically realizable or to lead to palindrome. Short physical widths are excluded by original width bounds and original no-pal-through100, never an arbitrary width cut.

## Exact proof

The earlier inverse-prefix enumerator covers each actual physical flat/growth transition, including exceptional outer10 growth. Use mixed-length cylinders, retaining shorter prefixes whenever they already exclude all continuations. `coverageCheck_sound` proves inclusion of every actual transition in an abstract verified coverage step. `coverChain_actual196` composes cover chains at arbitrary t (sufficiently old, using original width lower bound); finite early t is directly excluded by already-proved safety.

Seven new bad cylinders cover the two formerly surviving length-five cylinders, plus two longer subordinate patterns. Verified mixed-length inverse layer sizes from start to depth16:
7 -> 15 -> 22 -> 33 -> 31 -> 27 -> 22 -> 14 -> 15 -> 23 -> 22 -> 18 -> 10 -> 3 -> 2 -> 2 -> 0.
Kernel checked each exact coverage relation, maximum 33 prefix states in one layer. No finite-length orbit claim; local physical prefix simulation applies arbitrary widths and any later time.

The exact three-bit equation previously verified determines each pair coefficient. A general theorem `predictedWord_sound` relates any physical carry window to its coefficient word, and `no101_sound` excludes the prohibited local carry pattern. For initial carries 001 and seven additional carry bits, the kernel-checked local bit-word classification covers every valid resulting eight-coefficient word by prior five forbidden cylinders, the seven new excluded mixed-length cylinders, or one of the nine remaining length-eight cylinders. This finite check is a universally quantified local arithmetic classification over fixed-size bit windows, not a bounded experiment at selected widths.

All-age surviving length-eight candidates:
[5,10,5,0,0,0,0,0/5],
[5,10,5,0,0,0,5,10/15],
[5,10,5,0,0,5,10,5],
[5,10,5,0,0,5,15,9],
[5,15,9,9,9,9,15,5],
[5,15,9,9,9,9,9,15],
[5,15,9,9,9,9,9,9].
Neither complete profile class nor all first-palindrome cases eliminated. No claim about no-growth first hits or full 196 Lychrel.

## Verification
Strict Lean4.19.0 warning-as-error compile, official lean4checker pinned e11f65c651edd58d68ba260015d2bfde5102cd7f, separate imported 30-endpoint allowed-axiom audit. Exact 23 source/olean dependency pairs preserved. No sorry/admit/native_decide. Actual status/logs included separately; no whole-main build or publication claimed.

    export PATH=/workspace/shared/p196-toolchain/lean-4.19.0-linux/bin:$PATH
    export LEAN_PATH=.
    lean -j1 -DwarningAsError=true -o P196/DigitCarry/SurvivingCylinderAncestry.olean P196/DigitCarry/SurvivingCylinderAncestry.lean
    /workspace/shared/p196-toolchain/lean4checker/.lake/build/bin/lean4checker P196.DigitCarry.SurvivingCylinderAncestry
    lean -j1 -DwarningAsError=true SurvivingCylinderAncestryAudit.lean

Candidate dependency blobs:
09df04fa80bce53d43855a5cf489a539ff859e6e P196/DigitCarry/EntireGrowth11Ancestry.lean
b0cd518ddb8355234f2269da57941951521e419b P196/DigitCarry/ExampleFamilyExclusion.lean
a1c8688fdb01a1d7460535a60a4b43cff88014ea P196/DigitCarry/FifthClockFibers.lean
482544cc76d4a8713f76d11ac6d20f2227655113 P196/DigitCarry/Growth11Fibers.lean
3a8b65ea3b8817bcb3557b37cd812ba3d0199cbb P196/DigitCarry/GrowthAncestry.lean
1880a77a9ab334de9daf1509d11338b5046ef5c1 P196/DigitCarry/ParityBalance.lean
2023f030656d2bcfd9d59011297d9c9a6ed1f600 P196/DigitCarry/PrefixCylinderAncestry.lean
8db5a004793dc3beedc1f3d681169f2a2b5fb038 P196/DigitCarry/RemainingGrowth11Edge.lean
ff086cfd539ac252a0130b87c8b9d66db0c94097 P196/DigitCarry/SurvivingCylinderAncestry.lean
2f67b6601a0b6ae02862a27be42b335806fd47df P196/DigitCarry/ThirdClockAncestry.lean
19e1384962da3679830bdf4c1d364283af791f9c P196/DigitCarry/TwoClockParity.lean
