import P196.W20ScalarT240.Terminal73ElevenNextOneRefinedActual
import P196.W20ScalarT240.Terminal2ThirteenClosedActual

namespace W20ScalarT240.Terminal73ElevenNextOneTwo
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Selected (n a c m : Nat) : Prop :=
  (n=13 ∧ a=1 ∧ c=0 ∧ m=10) ∨
  (n=15 ∧ a=1 ∧ c=1 ∧ m=10)

theorem filter_selected (n a c m : Nat)
    (prior : Terminal73ElevenNextOneRefined.Selected n a c m)
    (notFourteen : n≠14) : Selected n a c m := by
  rcases prior with h | h | h
  · exact Or.inl h
  · exact False.elim (notFourteen h.1)
  · exact Or.inr h

theorem profile_not_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (e a b c d : Fin 2)
    (prior : Terminal73ElevenNextOneRefined.BaseProfile width rows base n e a b c d) :
    n≠14 := by
  intro fourteen
  have acarry : a.val=1 := by
    have chosen := prior.selected
    unfold Terminal73ElevenNextOneRefined.Selected at chosen
    rcases chosen with h | h | h <;> omega
  have q2 : (rows.getD (base+2) []).take 3=[3,9,13] := by
    simpa only [fourteen,acarry,Terminal0OneLargeFourth.third2,
      Terminal0OneLargeFourth.third1] using prior.prior.prior.q2
  exact Terminal2ThirteenClosed.caps_phase2_thirteen_excluded
    width rows hc base hb q2

structure BaseProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  prior : Terminal73ElevenNextOneRefined.BaseProfile width rows base n e a b c d
  not_fourteen : n≠14
  selected : Selected n a.val c.val (Terminal0OneLargeFourth.second5 n a.val c.val d.val)
  q5 : (rows.getD (base+5) []).take 2=[7,10]

theorem caps_base_one_large_fourth_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2, BaseProfile width rows base n e a b c d := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal73ElevenNextOneRefined.caps_base_one_large_fourth_three_profile
      width rows hc base hb n hn hn' entry
  have notFourteen := profile_not_fourteen width rows hc base hb n e a b c d prior
  have selected := filter_selected n a.val c.val _ prior.selected notFourteen
  have mten : Terminal0OneLargeFourth.second5 n a.val c.val d.val=10 := by
    rcases selected with h | h <;> exact h.2.2.2
  have q5 : (rows.getD (base+5) []).take 2=[7,10] := by
    simpa only [mten] using prior.prior.prior.q5
  exact ⟨e,a,b,c,d,⟨prior,notFourteen,selected,q5⟩⟩

/-- The full original73 terminal history and every earlier refinement
remain present. The intended n13 branch is retained explicitly. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal73ElevenNextOneRefined.ActualProfile
    width rows base w a b c d e f g j0 j1 j2 j3 j4
  early : BaseProfile width rows ((base+80)%240)
    ((rows.getD ((base+80)%240) []).getD 3 0) j0 j1 j2 j3 j4

theorem caps_phase73_eleven_next_one_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    ∃ w : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal73ElevenNextOneRefined.caps_phase73_eleven_next_one_three_profile
      width rows hc base hb entry nextOne
  have notFourteen := profile_not_fourteen width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb)
    _ j0 j1 j2 j3 j4 prior.early
  have selected := filter_selected _ j1.val j3.val _
    prior.early.selected notFourteen
  have mten : Terminal0OneLargeFourth.second5
      ((rows.getD ((base+80)%240) []).getD 3 0) j1.val j3.val j4.val=10 := by
    rcases selected with h | h <;> exact h.2.2.2
  have q5 : (rows.getD (((base+80)%240)+5) []).take 2=[7,10] := by
    simpa only [mten] using prior.early.prior.prior.q5
  exact ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,
    ⟨prior,⟨prior.early,notFourteen,selected,q5⟩⟩⟩

theorem caps_phase73_eleven_next_one_fourth_two_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    (rows.getD ((base+80)%240) []).getD 3 0∈[13,15] ∧
    (rows.getD (((base+80)%240)+5) []).take 2=[7,10] := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,profile⟩ :=
    caps_phase73_eleven_next_one_two_profile width rows hc base hb entry nextOne
  refine ⟨?_,profile.early.q5⟩
  have chosen := profile.early.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h <;> omega

#print axioms filter_selected
#print axioms profile_not_fourteen
#print axioms caps_base_one_large_fourth_two_profile
#print axioms caps_phase73_eleven_next_one_two_profile
#print axioms caps_phase73_eleven_next_one_fourth_two_values
end W20ScalarT240.Terminal73ElevenNextOneTwo
