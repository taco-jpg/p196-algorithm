# Original Q13 fifth7/sixth10: high/high source restriction and five ports

Status: SOURCE_ONLY_UNINVOKED. First native owner: /root.
Logical root: frontier_pending/phase13_seven_ten_high_high.

## Original caller

```lean
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
```

The final caps_low11_phase13_seven_ten_refined_ports theorem has exactly this original header. Its conditional detail first studies the SAME actual H13cut6=H15cut6=1 arm.

## New actual consequences

The retained incoming profile supplies width8 and Q13seventh<=16. The source13/15 quotient-one gates, actual17 cut5zero and two literal row blocks give:

- Q13seventh13/H13cut7one, H15cut7one, Q17sixth=6+H16cut7.
- Q13seventh14/H13cut7zero/H14cut7zero, then shifted14 low-dead exclusion forces H15cut7one and Q17sixth8.
- Q13seventh14/H13cut7zero/H14cut7one/H15cut7zero, with Q17sixth9 and H17cut6zero.

The removed corner has SAME source13 [8,6,6,8,7,10,14] with low7one/high7zero, source14 [17,12,12,16,15,1,9] with low7zero/high7zero/previous9, and actual15cut7zero. The existing shifted_no_low_dead_end applies at14/cut7.

All surviving Q17sixth values are6..9. The two actual17/18 edges, with distinct17/18/19 cut6 witnesses, force H19cut5one. The older complete profile then fixes Q21.take4=[9,5,13,8] and H21cut4one.

Consequently the original six-port list loses its high13/high15/low19/Q21fourth7 arm. RefinedPorts retains these five tuples in the order (H13cut6,H15cut6,H17cut5,H19cut5,Q21fourth,H21cut4):
(0,0,1,0,6,0);
(0,0,1,1,7,0);
(0,1,0,0,8,1);
(1,0,1,1,6,0);
(1,1,0,1,8,1).

## Source and dependency record

PURE679ec2aafdbecdacc01d492ee4e436c6466ea157 has7 audits.
Actual64b736181dd21e4afa431e874cbb3c584def3325 has4 audits.
Both complete Future/Incoming original histories remain inside ActualProfile. The shared row definitions come from pending LowHigh PUREcb823, without importing its Actual theorem.

This packet has two new subjects, five pending parents and229 accepted modules:236 modules in its complete cone. The combined four original-sixth10 pairs have8 pending subjects/229 accepted modules/237 total and38 ordered audits. Accepted suppliers remain reuse-only.

Static source/API checks191, findings0. Source/API files are remote/full-readback. The requested independent hand check is separately qualified; no native, finite evaluation or numerical query was performed by this author.
