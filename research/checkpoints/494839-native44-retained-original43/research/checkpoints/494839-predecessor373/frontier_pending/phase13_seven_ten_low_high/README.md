# Original Q13 fifth7/sixth10: conditional low/high seventh profile

Status: SOURCE_ONLY_UNINVOKED. First native owner: /root.
Logical root: frontier_pending/phase13_seven_ten_low_high.

## Original caller

```lean
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
```

The ports and fifth-values theorems return an implication whose antecedent is the SAME actual H13cut6=0 and H15cut6=1. The complete profile theorem exposes those two branch facts explicitly. The remaining five coarse ports retain their earlier status.

## New coupled consequences

The retained incoming profile derives width8 and Q13seventh>=5. The four actual13..16 cut7 inputs produce three early source patterns. The corner Q14=[17,12,12,16,15,0,9], actual14/15cut7one has low14cut7zero and previous high digit0, so the accepted shifted14 trap removes it.

The resulting Q17sixth4/5 profile joins the accepted Terminal17FifteenFuture.tail_certificate at its generic r2 input. Its full9/10/14 support is retained. The new same-row17..21 equations force:

- Q17.take6=[10,7,6,8,12,5] and H17cut6=0.
- Q18.take6=[1,15,12,17,4,11].
- Q19.take6=[6,7,9,11,12,6].
- Q20.take6=[12,15,9,3,5,13+H19cut6].
- Q21.take5=[9,5,13,8,9+H19cut6].
- H21cut5+H19cut6=1, H23cut5=0, H24cut5=1.
- H19cut6=0 additionally forces H22cut5=1.

Source13 seventh/cut7 is8/1 or9/0. The complete SourceCases predicate retains the correlated14/15/16 cut7 facts; free inlets remain independent.

The ActualProfile preserves both complete original-sixth10 pending histories, all new13..16cut7,17..20cut6,21..24cut5 witnesses, the exact rows13..25, the accepted reduced21 profile and the complete accepted25 profile.

## Dependencies and custody

Pending parents are the exact four sources from the Six-port Future and Incoming packets:
Future b7d607cd36a17eec609d597e2b4785a79579cb9e / 8f5811e51331e990b3f4c69dffb0e5f5dba3be03;
Incoming ae8b97e059948773407062c937c4b08d2d669169 / c460ae2b479f53bd6ae4fa63084ad85cc4feec54.
They remain source-only in this snapshot.

The complete cone has229 accepted modules and four pending parents. This packet adds two new sources with5+3 ordered audits. The six-source combined cone has235 modules and27 planned audits. No accepted source or finite classifier was replayed.

Static source/API checks:229, findings0. Semantic independently hand-checked the local inverse and actual shifted14 ports; its bounded check did not cover the later tail join. The source files and packet are remote/full-readback. No native or numerical query was performed by this author.
