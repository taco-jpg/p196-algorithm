# Twelve consumer: three actual width-index obligations

Status: source-only repair; no compilation, replay, acceptance or ref mutation.

Original source: c6f59129c6b9654facb6aa9c4fe46a690a60f27f
Repaired complete source: b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99
Exact three-stage forward/inverse delta: 99db5df9e532e98b2e23e0c0c875adc8809f7548
Original run/job: 51786868393 / 160098916825
Original full log: 20c327a9cbb31a5721fa2ea443ce7445cbaeebcc

The original native log reports exactly three consumer errors at 70:31, 71:31 and 72:31. They are the width arguments of the same finite equality hn at time 6 and columns 0, 1 and 2. The local proof already contains hL7 : 3 ≤ L 7. The second and third printed residuals explicitly treat L (6 + 1) separately from L 7.

Each repaired argument changes only its goal to the definitionally equal literal index:
- column 0: by change 0 < L 7; omega
- column 1: by change 1 < L 7; omega
- column 2: by change 2 < L 7; omega

The bound hL7 immediately proves all three strict inequalities. No additional hypothesis, width theorem, coefficient condition or history assumption is introduced. The hn applications and their transitivity with h0/h1/h2 are otherwise identical. All imports, options, public statement, other proof bytes and the single audit remain exact.

The complete inverse reconstructs the original 4,118-byte source. The new complete source is 4,166 bytes. The original classifier 76ea90f39386625e12bb06852308315df4fed6c1 remains byte-exact. That classifier compiled in the failed original gate; no canonical replay or acceptance was reached. The error-generated consumer sorryAx remains rejected, and no accepted result is claimed here.
