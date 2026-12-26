import P196.Boundaries.UniformCaps.NeutralNineCap.SparseRoot

/-! The existing closing-border argument adapted to the actual neutral cap.
The low inlet remains arbitrary and binary; the complete 227-to-zero edge
retains its physical right pads and its neutral replacement left border.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private def closingFrame (c : Nat) : CapFrame :=
  ⟨c,0,1,[2],[],[2],true,true,[3],[],[2],true,true,[9],[]⟩

private theorem closing_frame_eq (c : Nat) :
    rightFrame (tableFrame 75) c (9*c) 9 = closingFrame c := by
  rfl

/-- The genuine closing edge and the existing phase-zero terminal theorem
force the final root coefficient to be4 and the actual full low exit to be0.
Neither a fixed inlet nor a constant-width or charge premise is used. -/
theorem returning_neutral_root_terminal_four (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) (hroot : Q 0=P++[a]) :
    a=4 ∧ exitCarry ([9,9]++Q 227) (C 227)=0 := by
  let X : List Nat := 9::9::Q 227
  have hs := h 227 (by decide)
  have ha : Accept (closingFrame (C 227)) X ([9,9]++Q 0) := by
    have he := hs.2
    change Accept (rightFrame (tableFrame 75) (C 227) (9*C 227) 9)
      X ([9,9]++Q 0) at he
    simpa only [closing_frame_eq] using he
  have hb : exitCarry X (C 227)≤1 := exit_bound X (C 227) hs.1 ha.1
  have he : exitCarry X (C 227)=0 ∨ exitCarry X (C 227)=1 := by omega
  have hw : window X (C 227) 0 [2+exitCarry X (C 227)] [] [2] =
      ([9,9,9]++P)++[a] := by
    have hw := ha.2.2.1
    rw [hroot] at hw
    rcases he with he|he
    all_goals
      simp only [X] at he
      simpa [frameWindow,closingFrame,X,he,List.append_assoc] using hw
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp only [List.getLastD_concat] at hlast
  have ht := returning_neutral_root_terminal C Q h P a hroot
  constructor
  · rcases ht with ht|ht <;> omega
  · change exitCarry X (C 227)=0
    rcases ht with ht|ht <;> omega

/-- The two neutral collar cells preserve the incoming low carry, so the
actual cap-only closing exit is the same zero exit proved above. -/
theorem returning_neutral_closing_cap_exit_zero (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) (hroot : Q 0=P++[a]) :
    exitCarry (Q 227) (C 227)=0 := by
  have he := (returning_neutral_root_terminal_four C Q h P a hroot).2
  have hn := nine_carry (C 227) (h 227 (by decide)).1
  simpa only [List.cons_append,List.nil_append,exitCarry,hn] using he

#print axioms returning_neutral_root_terminal_four
#print axioms returning_neutral_closing_cap_exit_zero
end NeutralNineCap
