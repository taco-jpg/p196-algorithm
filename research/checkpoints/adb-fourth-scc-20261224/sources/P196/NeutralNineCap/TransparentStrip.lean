import P196.NeutralNineCap.TransparentHeadCycle
import Lean.PrivateName

namespace NeutralNineCap.TransparentStrip
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "stripHighAppendNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentFour
    `NeutralNineCap.TransparentFour.high_append_nine))

/-- A neutral leading coefficient on both ends can be removed without
    changing the actual ports or the complete right-border equation. -/
theorem strip_step (e c : Nat) (A B : List Nat)
    (h : TransparentStep e e c (9::A) (9::B)) :
    TransparentStep e e c A B := by
  rcases h with ⟨he,hc,hl,hh,hs⟩
  have ha := stripHighAppendNine A c hc
  rcases (by omega : e=0 ∨ e=1) with rfl | rfl
  · have hl' : (norm 10 A 0).2=c := by simpa [norm] using hl
    simp only [hiDigits] at hh
    simp only [List.cons_append,loDigits,hiDigits] at hs
    rw [ha] at hs
    have hd := congrArg (fun l : List Nat => l.headD 0) hs
    simp [wireNextRow] at hd
    have hr : (hiDigits A (1-c)).2=1 := by omega
    refine ⟨by decide,hc,hl',hr,?_⟩
    simp [wireNextRow,hr] at hs ⊢
    rw [ha]
    exact hs
  · have hl' : (norm 10 A 1).2=c := by simpa [norm] using hl
    simp only [hiDigits] at hh
    have hr : (hiDigits A (1-c)).2=0 := by omega
    simp only [List.cons_append,loDigits,hiDigits] at hs
    rw [ha] at hs
    refine ⟨by decide,hc,hl',hr,?_⟩
    rw [ha]
    -- The high vector of A++[9] is nonempty; dropping its last
    -- coefficient commutes with adjoining the leading high digit 9.
    have hne : (hiDigits A (1-c)).1++[9*c] ≠ [] := by simp
    cases hx : ((hiDigits A (1-c)).1++[9*c]) with
    | nil => exact False.elim (hne hx)
    | cons x X =>
      simp [wireNextRow,hr,hx] at hs ⊢
      exact hs

#print axioms strip_step
end NeutralNineCap.TransparentStrip
