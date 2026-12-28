# Exact sixth-predecessor finite parity

Status: SOURCE_ONLY_UNCOMPILED. The source and full3 audit contain complete proofs with no holes. Native verification has not occurred. P196 is undecided.

The preceding five-row family has m=2r+7 and fifth coefficient half

`[9,17,1,8,6,3] ++ [6,3]^r ++ [6,12,9,0,5]`, true centre14.

Use the existing `BOddGapElevenPreimageCertificates` neutral/growing walks unchanged. The old r=0 certificate is reused as an ancestor; its finite definitions are not a new transition relation. Existing first-three growing rejection is used directly.

For the neutral walk, the initial six targets leave exactly(0,0). One[6,3] block exchanges the singleton states(0,0) and(0,1). The fixed suffix takes(0,0) to[(0,0)] and(0,1) to[(0,0),(1,0)]. One structural induction therefore gives these exact endpoint lists according to r modulo2. The centre14 test rejects(0,0) and accepts(1,0); the latter has source centre6. Hence the finite neutral test accepts exactly odd r. The growing walk remains empty for every r because the retained first-three prefix already has no growing path.

This formal statement is about the exact existing finite walk. No arbitrary-r ordinary-predecessor iff or actual196 exclusion is claimed yet. The retained dd001313 `BOddGapElevenNoPreimage` has private generic actual-step/walk bridges and public fixed-width23 exclusions. Those generic bridges are the intended semantic attachment, but their public fixed-width conclusions cannot simply be applied at arbitrary r. A complete arbitrary-width attachment remains an explicit obligation.

The accepted FwdW3 guard does not exclude[4,18,10]: the independent retained-tree lookup gives wordCode8655, result some0. Thus that guard cannot replace the centre/whole-half parity argument.

Dependencies: current source-only `BOddGapElevenGrowingFiveRowWitness` and retained source-only `BOddGapElevenPreimageCertificates` at0292eb861c89ecfe6fe16cb1801d3fd123065e53. Reference `BOddGapElevenNoPreimage` atdd0013138f9b3a851c7161090cb1bd528eb9d732 is not imported into this finite module.
