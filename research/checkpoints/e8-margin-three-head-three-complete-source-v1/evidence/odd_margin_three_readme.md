# Margin-three head-three source unit

Status: SOURCE ONLY, UNCOMPILED. Three modules expose four new endpoints. No compiler, native execution, original artifact acquisition, binary read, or ref action was performed.

## Mathematical result

The first foundation excludes actual phase-eight prefixes [3,4,10,18] 和 [3,4,12,18] for a SAME positive 304*k return of width at least four. The actual clocks force the phase-fifteen second coefficient to be 10 or 11. The separate general late profile permits only the correlated pairs (12,1) or (17,0) at that coefficient 和 its next reverse scan.

The second foundation excludes the five prefixes [3,2,10,18], [3,2,16,18], [3,4,12,18], [3,6,14,18], 和 [3,8,16,18]. Four arms contradict accepted Crop reverse-port restrictions at phase nine or eleven; the remaining arm invokes the first foundation.

The interval source retains the SAME k, R, hk, h, n>=3, anchor 3+n+3=(R 0).length, actual phase-eight interval at indices 11+i for i<n, 和 first cap coefficient three. It derives actual A6(9)=10, A7(9)=1, H7(10)=0, x=A7(10)>=1, d+x<=9, 和 actual second/third coefficients (2*x,2*(d+x-1)). The parameter d comes from the SAME right-anchored profile. When n is odd, d is 5 or 8, so the five foundation cases exhaust the alternatives.

The preceding cell at index ten is proved unequal to eighteen by extending the SAME supplied interval to margin two, where the existing exact exclusion applies. No maximal-interval hypothesis is introduced.

## Exact source order

1. P196.NeutralNineCap.EightBulkThreeFourLatePrefixExclusion: db40609ddef63a2347bf0a0f4ffc04e1ad2be1bb, 24190 bytes; 1 endpoint(s).
2. P196.NeutralNineCap.EightBulkHeadThreeOddMarginPrefixes: 57da8257ff886d952ab26acf8b2e7098dbc11f29, 18001 bytes; 1 endpoint(s).
3. P196.NeutralNineCap.EightBulkMarginThreeHeadThree: 246901a0cbb7fe23da0b69e877507fc4dae0ceb1, 10452 bytes; 2 endpoint(s).

## Public statements

```lean
theorem returning_phase_eight_three_four_ten_twelve_prefix_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=3)
    (hb : cell (fullRow k R 8) 9=4)
    (hc : cell (fullRow k R 8) 10=10 ∨ cell (fullRow k R 8) 10=12)
    (hd : cell (fullRow k R 8) 11=18) : False
```

```lean
theorem returning_head_three_odd_margin_prefixes_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4≤(R 0).length)
    (ha : cell (fullRow k R 8) 8=3)
    (hprefix :
      (cell (fullRow k R 8) 9=2 ∧
        (cell (fullRow k R 8) 10=10 ∨ cell (fullRow k R 8) 10=16)) ∨
      (cell (fullRow k R 8) 9=4 ∧ cell (fullRow k R 8) 10=12) ∨
      (cell (fullRow k R 8) 9=6 ∧ cell (fullRow k R 8) 10=14) ∨
      (cell (fullRow k R 8) 9=8 ∧ cell (fullRow k R 8) 10=16))
    (hd : cell (fullRow k R 8) 11=18) : False
```

```lean
theorem returning_margin_three_head_three_correlated_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (ha : cell (fullRow k R 8) 8=3) :
    ∃ d, 1≤d ∧ d≤8 ∧
      (if n%2=0 then d=1 ∨ d=4 else d=8 ∨ d=5) ∧
      1≤cell (fullRow k R 7) 10 ∧
      d+cell (fullRow k R 7) 10≤9 ∧
      cell (fullRow k R 6) 9=10 ∧
      cell (fullRow k R 7) 9=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn 10=0 ∧
      cell (fullRow k R 8) 9=2*cell (fullRow k R 7) 10 ∧
      cell (fullRow k R 8) 10=2*(d+cell (fullRow k R 7) 10-1)
```

```lean
theorem returning_odd_margin_three_head_three_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 3+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18)
    (hodd : n%2=1)
    (ha : cell (fullRow k R 8) 8=3) : False
```

## Provider status

The two foundations each need 100 complete original622 records, the separately accepted Crop result, 和 five pending external source providers. The second foundation also imports the first new source. The interval source has a complete 146-module logical closure: 102 original records, seven separately accepted modules, 34 pending external providers, 和 three new sources.

This logical descriptor is not an admitted runtime input map. Accepted histories remain separate. It selects the reviewed ec013 FourEdge repair through unchanged interfaces 和 retains the failed 1e878 source as history. The consumed LEFT 3ca interface remains historical source-only evidence; its observed nil-case compilation failure 和 the separately progressing repair are explicit.

## Scope

The new conclusion excludes only the odd-n, head-three, right-anchored margin-three case. The even-n case 和 other heads remain separate. No interval occurrence, exterior carry choice, actual cap construction, or global P196 result is asserted.

All fixed-prefix equations use the same actual scans. Width four permits current cell eleven 和 terminal successor scan twelve. The interval anchor implies width at least nine; the inherited crop-seven source cell twelve 和 successor scan thirteen remain within their exact requirements.

## Custody

Complete immutable repository blobs, exact full readback, an additive detached candidate, whole canonical tree checks, 和 a full repository inventory are canonical. Under the existing Git project storage exception, duplicate Library Page fragments are not required. No full-Page-copy claim is made.
