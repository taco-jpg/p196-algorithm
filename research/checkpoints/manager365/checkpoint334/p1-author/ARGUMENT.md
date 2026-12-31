# Exact P1/0 residual transport

Status: SOURCE_ONLY_UNCOMPILED.
Selected source: dec0171ad5edab2449d271533635f1592af00271.

## Exact physical input

The input is H4NineAt on the same W/P and q/h/p/g/u/v: Q8/17,H9/P9,H outgoing0/1,P outgoing1/0. Every continued state retains full GrowingCoupledNineAt, H4CellsAt and TrueUVAt. The original context supplies the complete guard. The original before interval and full low at j remain fixed.

## One physical step from Q8/17

The true current Q ports give previous+ordinary=8+10*outer. The growing cell separates Qnext≤8, Qnext=9 and Qnext≥10. Actual H/P inlets0/1 and1/0 give Hnext≥9,Pnext≤9. The full original guard, through nine_band_step, supplies Gnext=9 or Gnext≤4.

The H/P equations retain four possibilities: low H10/P0..1/G1..4; H9/P9/G9; H12/P4/G9; H14/P9/G9. The low keeps H ordinary1,H reflected=Pnext,P ordinary0 and Gnext=1+2*Pnext+P reflected. The growing equation gives Qnext2/11. H9 gives Qnext1/10,H0/1,P1/0. H14 gives Qnext6/15,H1/1,P1/0. All current Q ordinary/reflected ports equal Qnext/10.

The Qnext9 boundary is explicitly retained before elimination: previous8/inlet0 gives H17/18, while previous17/inlet1 gives H7/8. Neither lies in9..14.

## H12/P4 contradiction with genuine next room

This candidate has Q4/13,H outlets1/0,P outlets0/0. Its actual G9 first proves the candidate index<j. Only then does the proof obtain the further physical cell. The same guard gives its G domain. Actual H/P recurrences force Hfollowing≤1; true growing previous4/13 gives Hfollowing≥3, including the Q9 boundary. This removes the candidate without selecting independent inlets or another exit.

## Exact reuse of Q1/10

The existing private h4_reversed_p_step uses Q1/10,H0/1,P1/0, actual maps, before interval and the same low. Its current H4 value is unused. The adapter changes only the private theorem name, the unused current H value to9, and the unused local name. Every other proof byte and scalar helper is literal.

This step keeps the full low H10/P0..1/G1..4 with Q9/18 and exact Q9 boundary ports. Its continued state is H9/P9,Q8/17,H0/1,P1/0. Actual P ordinary1 excludes FlatNineAt; no specialized UV phase is inferred.

## Distance to the supplied exit

ReversedPNineAt is the full disjunction of Q1/10 and Q8/17 with H9/P9,H0/1,P1/0. ReversedPStepData retains its whole input plus every low, H14 departure or correlated toggle.

Nat induction uses start+fuel=j. Fuel0 contradicts actual G9 with the original low at j. A low or departure ends at count1. Continuation shifts start by1, retains the original before interval and the same j, then uses smaller fuel. All natural-subtraction/index equalities are explicit.

The endpoint retains the original full low and before interval, a positive count≤j-i, the full actual state at every earlier walk index, and the full final step. It reaches either the SAME j with ReversedPLowAt or a strict-before-j ReversedPDepartureAt: H14/P9/G9,Q6/15,H1/1,P1/0 with full actual UV and Q/H/P cells.

## Remaining obligation

The H14 departure remains open. Its P outgoing1/0 differs from earlier departure contracts. This packet asserts no subsequent transition, specialized UV phase, constant global walk bound, actual occurrence or actual196 wrapper. Source inspection and audit requests do not constitute Lean elaboration or kernel acceptance.
