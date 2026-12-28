import P196.Direct196Nongrowth.HighSeventeenZeroActualBSeventeenExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
Compose the actual original13 D13=17 exclusion with the existing exact
actual F9 refinement. The remaining B columns are D13=15/16 and, when
F12=9, F13=6/7. Original caller inputs and parent files are unchanged.
No new scalar solver, enumeration, room or guard hypothesis is introduced.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenZeroActualBRemaining

theorem actual_high_seventeen_zero_b_remaining
    (t W : Nat) (f : Nat → Nat) (ht : 3≤t)
    (hf : Canonical (orbit 196 (t-3)) f W) (hRoom : 9≤W)
    (hPrefix : [columnSum f W 0,columnSum f W 1,columnSum f W 2,
      columnSum f W 3,columnSum f W 4,columnSum f W 5,
      columnSum f W 6]=[18,16,13,5,17,6,9]) :
    Palindrome (orbit 196 (t+7)) →
    columnSum f W 7=17 → columnSum f W 8=0 → columnSum f W 9=0 →
    columnSum f W 10=9 → columnSum f W 11=0 →
    let ff := columnSum f W
    let N := W+3
    let a := nextColumns ff W
    let e := nextColumns a (W+1)
    let d := nextColumns e (W+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    q 11=11 → (d 13=15 ∨ d 13=16) ∧
      (ff 12=9 → ff 13=6 ∨ ff 13=7) := by
  intro hPal hF7 hF8 hF9 hF10 hF11
  let ff := columnSum f W
  let N := W+3
  let a := nextColumns ff W
  let e := nextColumns a (W+1)
  let d := nextColumns e (W+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  intro hQEleven
  have hParent :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualF9Refinement.actual_high_seventeen_zero_f9_refinement
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11
  have hExcluded :=
    P196.Direct196Nongrowth.HighSeventeenZeroActualBSeventeenExcluded.actual_high_seventeen_zero_b_seventeen_excluded
      t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11 hQEleven
  have hDRemaining : d 13=15 ∨ d 13=16 := by
    rcases (hParent.2.2.2 hQEleven).1 with h15 | h16 | h17
    · exact Or.inl h15
    · exact Or.inr h16
    · exact (hExcluded h17).elim
  refine ⟨hDRemaining,?_⟩
  intro hF12Nine
  rcases hParent.1 with ⟨_hS12,_hD12,_hV11,_hGuard,hAD,hFPhases,_hRows⟩
  rcases hFPhases with hNine | hEighteen
  · rcases hNine with ⟨_hF12,_hBack12,_hLow13,_hRoom13,hFBridge⟩
    rcases hDRemaining with h15 | h16
    · exact Or.inl (Nat.add_right_cancel (hFBridge.symm.trans (hAD.trans h15)))
    · exact Or.inr (Nat.add_right_cancel (hFBridge.symm.trans (hAD.trans h16)))
  · exact ((by decide : (9:Nat)≠18) (hF12Nine.symm.trans hEighteen.1)).elim

#print axioms actual_high_seventeen_zero_b_remaining

end P196.Direct196Nongrowth.HighSeventeenZeroActualBRemaining
