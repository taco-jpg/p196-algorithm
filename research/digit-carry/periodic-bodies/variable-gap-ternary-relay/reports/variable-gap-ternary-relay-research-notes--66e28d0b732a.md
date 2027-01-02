# Variable-gap p3 body relay and controlled local phases

Analytic exact ordinary local construction; genuine true center possible for pure p3 body by the reflection alignment test below; no whole-seed recurrence established here.

Strict G-start reduced shadows z_i=2+6 b_i where b_i in {0,1}, each 1 isolated, consecutive ones separated by one or two zeros. Physical G output y_i=z_{i-1}+z_i equals10 at mixed pairs and4 at 00. Thus e_i=1 iff the pair touches a1. The following F emits q_i=2y_i-20e_i+e_{i-1}+e_{i+1}. On each gap from immediately after one 1 through the next 1 (inclusive), short gap1 yields S=[2,2], long gap2 yields L=[1,10,1]. This is exact for arbitrary gap sequence in the ordinary interior; tiles start after the marker, not at it.

The next four F passes give independent tiles:
S=[2,2] -> [4,4] -> [8,8] -> [16,16] -> [14,14]
L=[1,10,1] -> [3,0,3] -> [6,0,6] -> [12,0,12] -> [5,2,5].
Each assertion follows from exact strict F q'=2(q-9b)+Delta b, b the high category. At fourth F stage tile endpoints all reduce to5; next G gives S=[10,10], L=[10,7,7]; subsequent F emits S=[1+e_prev,2], L=[e_prev,15,15], e_prev=1 iff prior tile S.

At the intermediate S=[8,8], L=[6,0,6], the pure L body has exact GGFG return:
L -> [12,6,6] -> [9,9,12] -> [0,0,6] -> L.
After the second G all 9 ordinary blocks are matched11. For an isolated S followed L in an otherwise pure L background, the same macro maps S.L to [10,10,12,10,10], every other L unchanged. This is a non-neutral pulse, not a return. The alternative GGGF has the same result for isolated S, as the high-reduced output at the penultimate G is small.

Body control phases (rotations allowed):
A F-only cycle [10,4,10], [1,10,1], [3,0,3], [6,0,6], [12,0,12], [5,2,5].
B F-only cycle [10,7,7], [0,15,15], [2,11,11], [6,3,3], [12,6,6], [4,13,13].
Other phases C=[9,9,12], D=[0,0,6], D'=[0,0,12], D''=[1,1,4], E=[2,2,8].
B=[12,6,6] has exact FFFG return to rotation [6,6,12]. This is a possible variable control delay, not an actual head attachment. B -> G C -> G [3,0,3] or C -> F D -> F D' -> F D'' -> F E; D'' -> G [5,2,5]. Further G/F on E yields A again. The high-density GGFG loop alone cannot be an infinite actual calendar (exact physical head potential bounds the growth fraction of a closed head cycle by 1/2; the earlier factor2 assertion n+rev(n)≤2n was false and is retracted); six consecutive F clocks are also impossible with a positive physical head. Thus simply inserting a full F-only body cycle is NOT a solution.

Genuine periodic3 true center alignment: for a phase P, even source having m folded pairs is reflected iff P_i=P_(2m-1-i mod3); odd source iff P_i=P_(2m-i mod3), with center c=P_(m mod3) even. Each listed phase has two equal coefficients and unique even coefficient, so an appropriate residue m mod3 exists. Actual F/G terminal equations must still be checked across transitions, as in the exact cap3 body graph source baef53e4d7a34ec6e42adcfde391eae061a2610e.

Natural cap0 test fails analytically: even source m≡0 mod3, q0=11 and remaining low raw body [2,8,2] relative to absolute positions, gives actual G then F,F then G. Pure body phases [4,10,10] -> [10,1,1] -> [0,3,3] -> [3,3,6]; true odd centers4,10,0 then even. Actual prefixes differ by cap [2], [5], [10,2], [1,3,5] respectively. At last row all raw coefficients are low (<=9), including true terminal, so the next actual F is palindrome. This exact source family therefore fails by five clocks (not other caps or body calendars).

Exact compiled cap3 graph source baef53e4d7a34ec6e42adcfde391eae061a2610e explores only rotations of listed phases, real prefix3, actual clock, exact body seam, both true parities for any cycle, and fixed 100000 valid-edge resource cap. Independent run pending at creation. No broader cap scan or all-time existence claim.
