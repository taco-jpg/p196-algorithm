import P196.W20ScalarT240.Terminal5TenSixEightSixthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal5TenSixEightWidth
open Terminal5TenSixEightSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private abbrev take_value := p196TwoElevenFourThirteenTakeValue

/-- Both SAME scalar tails are used. The phase5 tail alone permits
base160/t10; the retained phase6 coefficient then rules out width6. -/
theorem profile_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (t : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2)
    (old : Terminal5TenSixEightSixth.ActualProfile width rows base t
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J) :
    7≤width := by
  by_cases wide : 7≤width
  · exact wide
  · have six : width=6 := by
      have lower := old.width_six
      omega
    exfalso
    have tail5 := caps_scalar_tail width rows hc (base+5) (by omega)
    have tail6 := caps_scalar_tail width rows hc (base+6) (by omega)
    rw [six] at tail5 tail6
    change (Q rows base 5).getD 5 0=scalar (base+5) at tail5
    change (Q rows base 6).getD 5 0=scalar (base+6) at tail6
    have source5 : t=scalar (base+5) := old.tval.trans tail5
    have value6 : (Q rows base 6).getD 5 0=u6 t E.val :=
      take_value _ _ 6 5 (by decide) old.q6
    have source6 : u6 t E.val=scalar (base+6) := value6.symm.trans tail6
    have selected : SourcePort t E.val := old.selected.1
    rcases hb with rfl | rfl | rfl
    · have four : t=4 := by simpa only [scalar] using source5
      rcases selected with h | h <;> omega
    · have sixteen : t=16 := by simpa only [scalar] using source5
      rcases selected with h | h <;> omega
    · have ten : t=10 := by simpa only [scalar] using source5
      have eone : E.val=1 := by
        rcases selected with h | h <;> omega
      have one : u6 t E.val=1 := by
        simp only [u6,ten,eone]
      have two : u6 t E.val=2 := by simpa only [scalar] using source6
      omega

/-- The complete old profile and every old carry witness remain explicit. -/
structure WideProfile (width : Nat) (rows : List (List Nat)) (base t : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2) : Prop where
  prior : Terminal5TenSixEightSixth.ActualProfile width rows base t
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J
  width_seven : 7≤width

theorem caps_phase5_ten_six_eight_width_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    ∃ t : Nat, ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J : Fin 2,
      WideProfile width rows base t
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J := by
  obtain ⟨t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,old⟩ :=
    Terminal5TenSixEightSixth.caps_phase5_ten_six_eight_sixth_profile
      width rows hc base hb entry five
  have wide := profile_width_seven width rows hc base hb t
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 l5 l6 l7 l8 l9 l10 E F G H I J old
  exact ⟨t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,⟨old,wide⟩⟩

theorem caps_phase5_ten_six_eight_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 5).take 5=[7,10,6,5,8])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    7≤width := by
  obtain ⟨t,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,l5,l6,l7,l8,l9,l10,E,F,G,H,I,J,old⟩ :=
    caps_phase5_ten_six_eight_width_seven_profile width rows hc base hb entry five
  exact old.width_seven

#print axioms profile_width_seven
#print axioms caps_phase5_ten_six_eight_width_seven_profile
#print axioms caps_phase5_ten_six_eight_width_seven
end W20ScalarT240.Terminal5TenSixEightWidth
