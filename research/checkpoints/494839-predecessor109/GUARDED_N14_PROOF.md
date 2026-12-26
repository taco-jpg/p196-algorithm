# Guarded original LOW/N14 exclusion

## Statement 和 verification

The theorem below has a successful local Lean compilation. All hypotheses concern the SAME `rows`, `width`, 和 block offset `b`. Its conclusion excludes the specified guarded N14 case; it does not decide P196.

```lean
theorem caps_phase20_low_fourteen_guarded_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw12 : 12 ≤ width)
    (h20 : (rows.getD (b+20) []).take 4 = [12,15,9,3])
    (h204 : (rows.getD (b+20) []).getD 4 0 = 3)
    (h205 : (rows.getD (b+20) []).getD 5 0 = 5 ∨
      (rows.getD (b+20) []).getD 5 0 = 14)
    (h206 : (rows.getD (b+20) []).getD 6 0 = 2 ∨
      (rows.getD (b+20) []).getD 6 0 = 11)
    (h207 : (rows.getD (b+20) []).getD 7 0 = 7 ∨
      (rows.getD (b+20) []).getD 7 0 = 16)
    (h18 : (rows.getD (b+18) []).take 4 = [1,15,12,8])
    (h208 : (rows.getD (b+20) []).getD 8 0 = 15)
    (h218 : (rows.getD (b+21) []).getD 8 0 = 14)
    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)
    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) : False
```

Source: `6c0a1e6e22cce0b22ee8ae18fa5ba6a6684930dd`. Original object: `55f2444d5259fc0df53b1c644f2d8a7679c2ba82`. First successful compilation:2.101564125s. Imported axiom report: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, new axiom, or `native_decide` supplies this result. The local distribution is qualified rather than authenticated official acceptance.

## Proof structure

Write `Q(s)=rows.getD(b+s)[]` 和 `H_s(k)=highCarry(b+s)(Q(s))k`. The previously compiled phase36 refinement supplies

```text
Q21.take10 = [9,5,13,6,8,7,9,13,14,9]
Q22.take10 = [18,11,6,13,16,15,9,7,9,9]
H21(10) = H22(10) = 0.
```

The existing next-zero profile then gives `1<=B<=9`, where `B=Q22[10]`. The actual high-carry recurrence gives `(B+H22(11))/10=0`. This is a condition on the actual omitted suffix carry, not a freely assigned replacement.

The retained eleven-cell start is `[18,11,6,13,16,15,9,7,9,9,B]`. Fourteen finite certificates cover source phases22 through35. At each edge, the actual guarded transport theorem supplies the true omitted suffix carry as an element of `Fin2`, imports the actual partial edge, 和 preserves membership in the next candidate set. The phase27 target guard reads its actual index6; the phase36 target guard reads its actual index4.

Moving edges occur at source24,28,32. The observed prefix consequently has lengths11,10,9,8 over the corresponding intervals. No other coordinate is discarded. The source sets were copied from one retained computation, but their validity as overapproximations is established separately by Lean's kernel checking each finite implication. The computation itself is not a proof axiom.

| Phase | Candidate count | Prefix length |
| --- | ---: | ---: |
| 22 | 9 | 11 |
| 23 | 9 | 11 |
| 24 | 18 | 11 |
| 25 | 11 | 10 |
| 26 | 22 | 10 |
| 27 | 15 | 10 |
| 28 | 30 | 10 |
| 29 | 22 | 9 |
| 30 | 43 | 9 |
| 31 | 46 | 9 |
| 32 | 91 | 9 |
| 33 | 78 | 8 |
| 34 | 155 | 8 |
| 35 | 130 | 8 |
| 36 | 0 | 8 |

At phase36, actual membership in the empty list is impossible. The public phase22 theorem formalizes that contradiction. The original N14 wrapper composes it with the previously established phase21/22 facts, preserving every original assumption.

## Scope 和 retained evidence

The exclusion covers all earlier E6, E15Z9, 和 Z14 alternatives consistent with the displayed original premises. Width>=12 和 both later guards remain explicit. LOW/N12, other R5 cases, guard removal, full cap construction, 和 original196 entry require separate theorems.

MATH_RESULTS.json records all22 new public results with full statements, successful original logs 和 object hashes. Earlier failed Boolean simplifications are retained separately; the final proof uses the actual guard hypotheses directly after normalizing both expressions. No successful dependency was recompiled. The independent scope audit checks the first port equation, every moving crop, the exact two guard coordinates, 和 noncircular use of the existing refinement.
