# Remaining physical adapter obligation

Status: unproved adapter obligation; the raw arithmetic source is complete but uncompiled.

Preserve the following original576-byte physical premise block exactly (it is copied from the existing FourEight physical source7877a89ac5b0b527c5136b574014d98597a1cb8d):

```lean
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
```

Add the correlated initial condition
`(s 3 = 4 ∧ s 4 = 5) ∨ (s 3 = 8 ∧ s 4 = 15)`
和 the SAME row6 condition
`(iterPairs s L 6).2 3 = 9`.
The intended conclusion is
`(iterPairs s L 6).2 4 ≠ 11`.
Do not discard or weaken any of the original eight premises.

## Actual-row bindings

For Rj=(iterPairs s L j).2 和 Wj=(iterPairs s L j).1, bind:
- Yj = Rj 4; Zj = Rj 5.
- Cj=carry Rj (Wj-5); Ej=carry Rj (Wj-6).
- b3=carry R3 (W3-4), never C3.
- a=carry R1 4, correlated with the chosen initial pair:0 for(4,5),1 for(8,15).

Reuse the existing alignment/FifthPhysical source interfaces 和 the original FourEight physical derivation of the fourth trace16,14,9 at rows3,4,5. The existing width-six bound suffices for coefficient index5; width7 must not be introduced.

Supply the two common first-row equations Y1=10+C0 和 Y2=(Y1+a)%10+(9-a) by the actual row0 nongrowth 和 row1 growth, with the branch-correlated X1=8 or17. Then supply all remaining raw fifth equations, actual B2/B4/B5 cuts1/0/1, linked C2/C3/C5 quotient equations, 和 sixth emissions from the same rows.

The raw theorem intentionally does not require C0=(Z0+E0)/10, a bound on Z1, or the unused C4 sixth cut. These omitted arithmetic premises do not authorize changing the original physical statement. The existing physical clock/head/terminal premises are all retained in the eventual caller, even though this contradiction uses no future sixth rows.

No arbitrary inverse witness, independently chosen row, separate carry realization, finite-census conclusion, or ordinary196 reachability claim is justified by this packet. Independent source review, the actual physical adapter, strict native compilation, same-object replay, full-type audit, 和 final axiom reports remain outstanding.
