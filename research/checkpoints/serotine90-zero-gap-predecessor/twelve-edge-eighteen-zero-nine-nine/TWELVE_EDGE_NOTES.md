# Twelve-edge exclusion of prefix18,0,9,9

Status: complete source; independent source/API review3dc8f414decb560aeb03313911ab7674a06f994b PASS; native pending.
Source:c6f59129c6b9654facb6aa9c4fe46a690a60f27f; public type:15210b73393160bd638b13a657fa41723d0ece90.
One public theorem/audit: eighteen_zero_nine_nine_has_no_twelve_predecessors.

Imports: classifier18df5e5b7d39ae968786e812dafaedfdc575ec3f; acceptedTenbe2c8f0ab9e5c1969882fe4f3014ea721692a2b1; Oddce6f191fca8b86317b484014bb20dd2b6c3ddf10; Even902d9ede8a4d3b3ddaf127344de03d0207cd25b4.

The supplied q0..q12 history has twelve complete finite nextColumns joins at actual nextWidth values. Only q0 admissibility and width>=4 are assumed. Existing Foundation admissible_next/admissible_congr propagate admissibility; nextWidth is nondecreasing. Apply the five-edge classifier to q7..q12. Its final EarlierPrefixCases gives three branches.

1. Prefix10,1,18 is impossible at q7 because q6 is its actual admissible predecessor and acceptedTen excludes such an output.
2. Prefix10,1,9,0 is impossible at q7 by the seven-edge exclusion on q0..q7.
3. Prefix10,10,18,{0,9} is impossible at q7 by the four-edge exclusion on q3..q7.

All applications retain SAME rows, widths, and full finite joins. No clock sequence, ancestor existence, census completeness, actual196 occurrence, low final state, or first-hit minimality is assumed. Twelve is sufficient; no sharpness claim.

The actual196 application uses existing canonical representation APIs. Clock correction from the original88 interface: q90=columnSum h88 U corresponds to canonical time t-5, whereas its weighted value is orbit196(t-4). The actual predecessor p therefore corresponds to canonical time t-6, with weighted value orbit196(t-5). Twelve earlier physical edges begin at canonical time t-18 (minimum92 when t>=110). Apply the existing time100 width bound only to the FINAL canonical time t-6>=104. Its width>=47, together with twelve increases of at most1, implies earliest width>=35. No assumption that the earliest time is already>=100 is valid or needed. No new orbit computation is needed.
