# Q exposure and preserved exit-port comparison

The current extension retains the repaired Foundation import and both original full14 declarations and literal audits. The added full14 endpoint has the exact F5=6 domain. Its inherited proof is copied through hSame; only the final construction exposes SAME iterPairs6, its existing admissibility, and List.take6 of hQPrefix. The original iterPairs7 width and S6=13 are retained. No carry arithmetic, clock proof or search is added. Source c9eed43346956f488452ed726fef40bed69bc691 is a separate downstream dependency, not imported or replayed here.

## Deferred SAME-cut port comparison

Authority: full37 source60a36d598cb38e1036cb4195067e540a844eaff5. Here bc/bb are actual reflected C/B carries at cut+1, with their existing bit bounds.

| K,J,C | B | F | Old instances | F<15 instances |
|---|---|---|---:|---:|
| 4,9,9 | 9 | 9 | 1 | 1 |
| 5,12,4 | 9 | 9 | 1 | 1 |
| 5,12,4 | 10 | bb | 2 | 2 |
| 5,12,5 | 11+bc | 2+2bc+bb | 4 | 4 |
| 6,13,6 | 13+bc | 6+2bc+bb | 4 | 4 |
| 6,13,7 | 15+bc | 10+2bc+bb | 4 | 4 |
| 6,14,8 | 17 | 14, bc=bb=0 | 4 | 1 |
| 6,14,9 | 9 | 9 | 1 | 1 |

The previous21 ports reduce to18; all eight structural families survive. Exactly three tuples (K,J,C,B,F;bc,bb) disappear:
(6,14,8,17,15;0,1), (6,14,8,18,16;1,0), (6,14,8,18,17;1,1).
Surviving F values cover0..14. Both phase-six M0/M9 exits remain.
This is substitution into the retained formulas, not a new classification search or a global realizability claim.

Ordinary Lean-facing arithmetic core, not compiled here:

```lean
theorem seventh_exit_below_fifteen (F B bc bb : Nat)
    (hF : F = 14 + 2 * bc + bb) (hB : B = 17 + bc)
    (hBound : F < 15) :
    F = 14 ∧ B = 17 ∧ bc = 0 ∧ bb = 0 := by
  omega
```

The separate actual full19 bound is sourceb680e091427c9595b2ffc40e30f73cae2e03f805,
ActualPrecenterFirstHitBounds.actual_precenter_six_exit_lt_fifteen.
That route retains SAME FullProfiledRun(t+6,L,3) and cut>=13. The original richR3 only gives cut>=7; no unconditional13 bound is inferred. Root's stronger Q-clock composition is separate and is not assumed here.

No old producer, graph, census, source-review suite, native, host, original acquisition or ref action was executed.
