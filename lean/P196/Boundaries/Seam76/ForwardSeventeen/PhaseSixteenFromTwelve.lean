import P196.Boundaries.Seam76.Leading11Chain.PhaseFifteenReset

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

def incrementHead : List Nat → List Nat
  | [] => []
  | a :: A => (a+1) :: A

private theorem zip_increment (L H : List Nat) (a : Nat) :
    List.zipWith (· + ·) L ((a+1) :: H)=
      incrementHead (List.zipWith (· + ·) L (a :: H)) := by
  cases L with
  | nil => rfl
  | cons x X => simp [incrementHead,Nat.add_assoc]

/-- Phase16 has exactly the phase12 inlets and right data. Its high-left
coefficient is larger by1 in either actual high-exit case. -/
private theorem window16_increment12 (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18) :
    middleWindow 16 Q=incrementHead (middleWindow 12 Q) := by
  let lo := (norm 10 Q 0).2
  let hi := (norm 10 Q.reverse 1).2
  have hlo : lo≤1 := norm_carry_le_one 10 (by decide) Q 0 hQ (by decide)
  have hhi : hi≤1 := norm_carry_le_one 10 (by decide) Q.reverse 1
    (fun x hx => hQ x (List.mem_reverse.mp hx)) (by decide)
  have l01 : lo=0 ∨ lo=1 := by omega
  have h01 : hi=0 ∨ hi=1 := by omega
  have f12 := frames_checked ⟨12,by decide⟩
  have f16 := frames_checked ⟨16,by decide⟩
  have li12 : lowInlet 12=0 := congrArg Frame.lowIn f12
  have li16 : lowInlet 16=0 := congrArg Frame.lowIn f16
  have hi12 : highInlet 12 0=1 := congrArg Frame.highIn f12
  have hi16 : highInlet 16 0=1 := congrArg Frame.highIn f16
  have lh : lowHead 16 lo=lowHead 12 lo := by
    rcases l01 with h0 | h1
    · rw [h0]
      exact (congrArg Frame.lowHead0 f16).trans (congrArg Frame.lowHead0 f12).symm
    · rw [h1]
      exact (congrArg Frame.lowHead1 f16).trans (congrArg Frame.lowHead1 f12).symm
  have rh : highRight 16 lo=highRight 12 lo := by
    rcases l01 with h0 | h1
    · rw [h0]
      exact (congrArg Frame.highRight0 f16).trans (congrArg Frame.highRight0 f12).symm
    · rw [h1]
      exact (congrArg Frame.highRight1 f16).trans (congrArg Frame.highRight1 f12).symm
  have hl12 : highLeft 12 hi=[2+hi] := by
    rcases h01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highLeft0 f12
    · simpa only [h1] using congrArg Frame.highLeft1 f12
  have hl16 : highLeft 16 hi=[3+hi] := by
    rcases h01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highLeft0 f16
    · simpa only [h1] using congrArg Frame.highLeft1 f16
  unfold middleWindow middleOut
  simp only [seamLow,seamHigh,li12,li16,hi12,hi16]
  change List.zipWith (· + ·) ((norm 10 Q 0).1 ++ lowHead 16 lo)
    (highLeft 16 hi ++ ((norm 10 Q.reverse 1).1.reverse ++ highRight 16 lo))=
      incrementHead (List.zipWith (· + ·) ((norm 10 Q 0).1 ++ lowHead 12 lo)
        (highLeft 12 hi ++ ((norm 10 Q.reverse 1).1.reverse ++ highRight 12 lo)))
  rw [lh,rh,hl12,hl16]
  simp only [List.cons_append,List.nil_append]
  rw [show 3+hi=(2+hi)+1 by omega]
  exact zip_increment _ _ _

/-- Complete actual phase16 acceptance reuses the proved phase12 terminal10
construction. Only the retained first output coefficient increases by1. -/
theorem phase16_tail10_accepted (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    mwedgeOK 10 (localEdge 16 (A ++ [10]) (incrementHead (twelveTailTenOut A)))=true := by
  have hQ : ∀ x ∈ A ++ [10], x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  have h12 := phase12_tail10_accepted A hA
  have w12 := ((localEdge_iff_window_variable 12 (by decide) _ _ hQ).mp h12).2.1
  change middleWindow 12 (A ++ [10])=targetMiddle 12 (twelveTailTenOut A) at w12
  have f12 := frames_checked ⟨12,by decide⟩
  have f16 := frames_checked ⟨16,by decide⟩
  have tl12 : targetLeft 12=[] := congrArg Frame.targetLeft f12
  have tr12 : targetRight 12=[2] := congrArg Frame.targetRight f12
  have tl16 : targetLeft 16=[] := congrArg Frame.targetLeft f16
  have tr16 : targetRight 16=[2] := congrArg Frame.targetRight f16
  have hz : twelveTailTenOut A≠[] := by
    intro he
    have hw := accepted_width_eq 12 (by decide) _ _ h12
    rw [he] at hw
    simp only [List.length_nil,List.length_append,List.length_cons] at hw
    omega
  have hadd : incrementHead (twelveTailTenOut A ++ [2])=
      incrementHead (twelveTailTenOut A) ++ [2] := by
    cases h : twelveTailTenOut A with
    | nil => exact False.elim (hz h)
    | cons a R => rfl
  have hw := window16_increment12 (A ++ [10]) hQ
  rw [w12] at hw
  simp only [targetMiddle,tl12,tr12,List.nil_append,hadd] at hw
  have hlo := seamLow_exit_le 16 (A ++ [10]) hQ
  have hhi := seamHigh_exit_le 16 (A ++ [10]) hQ
  have l01 : (seamLow 16 (A ++ [10])).2=0 ∨ (seamLow 16 (A ++ [10])).2=1 := by omega
  have h01 : (seamHigh 16 (A ++ [10])).2=0 ∨ (seamHigh 16 (A ++ [10])).2=1 := by omega
  have hp0 : prefixMatches 16 0 := of_decide_eq_true (congrArg Frame.prefix0 f16)
  have hp1 : prefixMatches 16 1 := of_decide_eq_true (congrArg Frame.prefix1 f16)
  have hs0 : suffixMatches 16 0 := of_decide_eq_true (congrArg Frame.suffix0 f16)
  have hs1 : suffixMatches 16 1 := of_decide_eq_true (congrArg Frame.suffix1 f16)
  apply (localEdge_iff_window_variable 16 (by decide) _ _ hQ).mpr
  change prefixMatches 16 (seamHigh 16 (A ++ [10])).2 ∧
    middleWindow 16 (A ++ [10])=targetMiddle 16 (incrementHead (twelveTailTenOut A)) ∧
    suffixMatches 16 (seamLow 16 (A ++ [10])).2
  refine ⟨?_,?_,?_⟩
  · rcases h01 with h0 | h1
    · simpa only [h0] using hp0
    · simpa only [h1] using hp1
  · simpa only [targetMiddle,tl16,tr16,List.nil_append] using hw
  · rcases l01 with h0 | h1
    · simpa only [h0] using hs0
    · simpa only [h1] using hs1

#print axioms phase16_tail10_accepted

end N76FlexibleCaps
