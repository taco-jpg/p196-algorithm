# Original low13 fifth7/sixth10: six correlated returns

Status: SOURCE_ONLY_UNINVOKED. Root owns the first Lean invocation.
Logical root: frontier_pending/phase13_seven_ten_future.

## Exact caller

Both caps_phase13 source restrictions are coefficients of the same physical row:
```lean
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
```

There is no added width, cut, or later-row hypothesis. Accepted918e derives width7 internally.
This caller differs from the earlier original Q13sixth9 / Q17sixth10 work, and from the pending original Q13sixth11 closure.

## New transport

Let a,b,c,d be the actual13,14,15,16 cut6 witnesses. The four exact rows are:
- Q14.take6=[17,12,12,16,15,a].
- Q15.take6=[8,11,6,10,13,6+a].
- Q16.take6=[17,2,14,1,7,13+2*a+c].
- Q17.take5=[10,7,6,8,11+2*a+c].

The full late profile keeps independent e,f,g,h=actual17,18,19,20 cut5 and z=actual21 cut4.
It retains the complete accepted phase13 fifth profile and phase21 ActualProfile/ReducedProfile.

## Six correlated ports

The tuple order is (a13cut6,c15cut6,e17cut5,g19cut5,Q21fourth,z21cut4):
```
(0,0,1,0,6,0)
(0,0,1,1,7,0)
(0,1,0,0,8,1)
(1,0,1,1,6,0)
(1,1,0,0,7,0)
(1,1,0,1,8,1)
```

Thus the proposed original-caller corollary is actual H17cut5 + actual H15cut6 = 1.

## Public interface

Namespace W20ScalarT240.Terminal13SevenTenFuture.
- caps_low11_phase13_seven_ten_early_profile retains all actual13..17 rows and cut6 witnesses.
- caps_phase17_eleven_fourteen_late_profile attaches the accepted global21 restrictions at the same rows.
- caps_low11_phase13_seven_ten_profile returns the complete nested EarlyActualProfile and LateActualProfile.
- caps_low11_phase13_seven_ten_ports returns the six actual tuples.
- caps_low11_phase13_seven_ten_carry returns the carry complement.

## Reused exclusions

The new bridge calls accepted61ac for the phase17fifth11 inlet, accepted34156 for phase21fourth9, and accepted34b9 for the phase20ten/phase21four port. The last moving-column obstruction is reused without a new generic trap proof.

## Exact subject pins

PURE b7d607cd36a17eec609d597e2b4785a79579cb9e, 3805 bytes, SHA256 7334c01ca3f98ab0241a3eaf9010efa30181e47dfeef9ff7a78d3c40cf2d3be7.
ACTUAL 8f5811e51331e990b3f4c69dffb0e5f5dba3be03, 16722 bytes, SHA256 62c2abbc003f5dcdf5b5e6aff7556d5cbff32d9ec4229371abfd8925648b1615.
Ordered audits:5 PURE +5 ACTUAL.
Complete API 4ca0a158d59f88aa538c829625b123350a305cdb.
Static review d6aeda1eed0e64894bac4eedcb3aa04c34f21c98:187 checks,0 findings.
Scope 97baea5d39232d24c812d4775fe95698e2bb234c:2 new subjects,229 accepted imports,231 total modules,10 audits.

The independent Semantic hand check covers the four early literal rows only. It does not certify the later six-case gate or a native result. No numerical diagnostic, compiler invocation, accepted replay, or stronger whole-low13 closure is claimed.
