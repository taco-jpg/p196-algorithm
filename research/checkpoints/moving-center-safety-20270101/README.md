# Exact moving-center safety, 2027-01-01

Intake main e0774f7347e9a91e6b04f56a5fadf89e7ba0963a, original Lean Lychrel196 definitions and terminal-scalar-front checkpoint at 2988f90fd609a1841e5451016ae96a8bb506e15d. No accepted existence proof. Paper/executed arithmetic only, not Lean verified.

## Result

For strict alternating FG, the oriented bulk (0,9,9) has an exact moving true-center collar of five pairs. At initial bulk phase 2, even width, the collar is (9,2,10,8,1). Its four-phase sequence is:

| Phase | Folded collar | True center | Actual (low,high) output pairs in next collar |
|---|---|---|---|
|0|9,2,10,8,1|absent|(9,9),(2,3),(0,0),(9,8),(1,1)|
|1|18,5,0,17,2|absent|(9,9),(6,8),(0,5),(7,1),(3,7)|
|2|18,14,5,8,10|2|(9,9),(5,4),(6,5),(8,9),(0,0)|
|3|18,9,11,17,0|5|(0,9),(2,0),(8,2),(1,7),(0,1)|

Each phase produces an unequal pair in the collar itself. After 12 clocks the oriented bulk, cut phase, cap and center return, with six actual overflows adding three pairs. The true center alternates absent, absent, 2, 5. At odd-to-even G the cap advances one column; its low emitted digit at the vacated column is exactly the periodic bulk low digit, and the outgoing high carry agrees with the periodic interface at each phase. Non-nine resets every <=3 bulk columns make these interfaces independent of stock length. This is a finite identity proving conditional all-time nonpalindromicity, for any actual exterior that supplies this bulk calendar forever and stays separated. It does NOT supply such an exterior; the prior stationary 12-clock head obstruction remains.

## Exact arbitrary-width moving-cap search

At a spatial interface keep time vectors L (incoming low), H (outgoing high), P (current low emitted digit on odd-to-even G, otherwise zero), Q (outer neighbor high emitted digit on even-to-odd G, otherwise zero). Choose q_0 in 0..18 and at each phase the inner high incoming bit h; compute (L',l)=divmod(q+L,10), (H,v)=divmod(q+h,10), requiring prescribed H. On F q'=l+v; on even G q'=l+Q; on odd G require l=P, choose inner low digit p in 0..9 and q'=p+v. Inner interface is (L',h,p on odd G, v on even G), otherwise zero in the digit slots. Require q_T=q_0. The center terminal requires H=L on even phases, with next center Q on even G; for odd phases divmod(2c+L,10)=(H,d), with next center d on F or require P=d on odd G. Require center closure. Each transfer edge carries the mask of phases in which emitted low/high digits differ; union masks along paths. Finite state BFS with this mask is exact for arbitrary width in the specified periodic moving-collar class.

Executed search found physical center closures for all 12 parity/phase starts of the two remaining calendars from spacetime-birth-exterior. With safety masks: five strict-FG starts found, one capped; all six starts for 10010101010100 exhausted (3424 states per even start, 3200 per odd), excluding cap-plus-bulk-only full safety for that exact T14 class, not head-provided safety or larger time multiples. Longer exterior finite-horizon searches capped, not exclusions.

## Exterior restriction

For any infinite strict-FG orbit of width >=4, at F-start the first folded coefficient a<=9. a<=4 either cannot produce the next G or leads to a=10; for a=5..7 the FG return 2a+h-9 decreases a. a=8 must take h=1, a=9 h=0. Exact two-pair relaxed transfer graph with unrestricted deeper bits eliminates a=9 (19 states, sink removal reaches empty); a=8 has live second coefficients {11,12,13,14,16,17,18}. Thus a=8 at F and 17 at G is necessary. This is not an existence proof.

## Reproduction

Run the adjacent verify.py and head.py. The independent verifier checks all 12 cap identities, 400 actual decimal steps of the family (7,9,9)(0,9,9)^k(0,9)(9,2,10,8,1), k=1..100, no initial center, first 4 clocks FGFG; and 30000 random ordinary integer carry/center comparisons (13471 F,8255 even G,8274 odd G). Those concrete seeds are only finite examples. Lean and Lake unavailable (exit 127); Serotine registration AGENT_LIMIT. No changed definitions or claimed kernel verification.

Next: synthesize a nonstationary or period-multiplied head, with a=8 and live b, whose genuine interface feeds the strict-FG ring and does not deplete the stock. The explicit moving cap now removes the separate center and safety obligations conditionally.
