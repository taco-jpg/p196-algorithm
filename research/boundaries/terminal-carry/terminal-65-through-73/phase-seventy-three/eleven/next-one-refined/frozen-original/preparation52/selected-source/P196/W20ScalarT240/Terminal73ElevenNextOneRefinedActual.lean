import P196.W20ScalarT240.Terminal73ElevenNextEarlyActual
import P196.W20ScalarT240.Terminal2SeventeenClosedActual

namespace W20ScalarT240.Terminal73ElevenNextOneRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Selected (n a c m : Nat) : Prop :=
  (n=13 ∧ a=1 ∧ c=0 ∧ m=10) ∨
  (n=14 ∧ a=1 ∧ c=0 ∧ m=14) ∨
  (n=15 ∧ a=1 ∧ c=1 ∧ m=10)

theorem filter_selected (n a c m : Nat)
    (prior : Terminal0OneLargeFourthRefined.RefinedSelected n a c m)
    (notSixteen : n≠16) : Selected n a c m := by
  rcases prior with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (notSixteen h.1)

theorem profile_not_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (e a b c d : Fin 2)
    (prior : Terminal0OneLargeFourthRefined.RefinedProfile
      width rows base n e a b c d) : n≠16 := by
  intro sixteen
  have carry := Terminal0OneLargeFourthRefined.refined_carry n a.val c.val
    (Terminal0OneLargeFourth.second5 n a.val c.val d.val) prior.selected
  have q2 : (rows.getD (base+2) []).take 3=[3,9,17] := by
    simpa only [sixteen,carry.1,Terminal0OneLargeFourth.third2,
      Terminal0OneLargeFourth.third1] using prior.prior.q2
  exact Terminal2SeventeenClosed.caps_phase2_seventeen_excluded
    width rows hc base hb q2

/-- The complete four-port predecessor remains present; only n16 is
removed by the generic actual phase2 obstruction. -/
structure BaseProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  prior : Terminal0OneLargeFourthRefined.RefinedProfile width rows base n e a b c d
  not_sixteen : n≠16
  selected : Selected n a.val c.val (Terminal0OneLargeFourth.second5 n a.val c.val d.val)

theorem caps_base_one_large_fourth_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (hn : 12≤n) (hn' : n≤18)
    (entry : (rows.getD base []).take 4=[17,3,1,n]) :
    ∃ e a b c d : Fin 2, BaseProfile width rows base n e a b c d := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal0OneLargeFourthRefined.caps_base_one_large_fourth_refined_profile
      width rows hc base hb n hn hn' entry
  have notSixteen := profile_not_sixteen width rows hc base hb n e a b c d prior
  exact ⟨e,a,b,c,d,⟨prior,notSixteen,
    filter_selected n a.val c.val _ prior.selected notSixteen⟩⟩

/-- All seven terminal witnesses and all five early witnesses remain
separate, with the full original73 incoming/late and early histories. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal73ElevenNextEarly.ActualProfile
    width rows base w a b c d e f g j0 j1 j2 j3 j4
  early : BaseProfile width rows ((base+80)%240)
    ((rows.getD ((base+80)%240) []).getD 3 0) j0 j1 j2 j3 j4

theorem caps_phase73_eleven_next_one_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    ∃ w : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal73ElevenNextEarly.caps_phase73_eleven_next_one_early_profile
      width rows hc base hb entry nextOne
  have notSixteen := profile_not_sixteen width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb)
    _ j0 j1 j2 j3 j4 prior.early
  have selected := filter_selected _ j1.val j3.val _
    prior.early.selected notSixteen
  exact ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,
    ⟨prior,⟨prior.early,notSixteen,selected⟩⟩⟩

theorem caps_phase73_eleven_next_one_fourth_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    (rows.getD ((base+80)%240) []).getD 3 0∈[13,14,15] := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,profile⟩ :=
    caps_phase73_eleven_next_one_three_profile width rows hc base hb entry nextOne
  have chosen := profile.early.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h | h <;> omega

#print axioms filter_selected
#print axioms profile_not_sixteen
#print axioms caps_base_one_large_fourth_three_profile
#print axioms caps_phase73_eleven_next_one_three_profile
#print axioms caps_phase73_eleven_next_one_fourth_three_values
end W20ScalarT240.Terminal73ElevenNextOneRefined
