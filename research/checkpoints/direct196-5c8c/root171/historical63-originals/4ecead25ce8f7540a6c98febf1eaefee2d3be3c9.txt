import P196.W20ScalarT240.Terminal73ElevenNextSixRefinedActual
import P196.W20ScalarT240.Terminal2ThirteenClosedActual

namespace W20ScalarT240.Terminal73ElevenNextSixTwo
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def Selected (n a c m : Nat) : Prop :=
  (n=1 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=10 ∧ a=0 ∧ c=1 ∧ m=10)

theorem filter_selected (n a c m : Nat)
    (prior : Terminal73ElevenNextSixRefined.Selected n a c m)
    (notZero : n≠0) : Selected n a c m := by
  rcases prior with h | h | h
  · exact False.elim (notZero h.1)
  · exact Or.inl h
  · exact Or.inr h

theorem profile_not_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (e a b c d : Fin 2)
    (prior : Terminal73ElevenNextSixRefined.BaseProfile
      width rows base n e a b c d) : n≠0 := by
  intro zero
  have carry : a.val=0 :=
    Terminal0SixEarly.selected_carry _ _ _ _ prior.prior.selected
  have q2 : (rows.getD (base+2) []).take 3=[3,9,13] := by
    simpa only [zero,carry,Terminal0SixEarly.third2,Terminal0SixEarly.third1]
      using prior.prior.q2
  exact Terminal2ThirteenClosed.caps_phase2_thirteen_excluded
    width rows hc base hb q2

/-- The entire earlier six-family profile is retained. Only n=0 is
removed using its own actual phase2 prefix. All five early witnesses
and the older cut2 identities remain in the nested prior. -/
structure BaseProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  prior : Terminal73ElevenNextSixRefined.BaseProfile
    width rows base n e a b c d
  not_zero : n≠0
  selected : Selected n a.val c.val
    (Terminal0SixEarly.second5 n a.val c.val d.val)
  phase5_ten : (rows.getD (base+5) []).take 2=[7,10]

theorem caps_base_six_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2, BaseProfile width rows base n e a b c d := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal73ElevenNextSixRefined.caps_base_six_three_profile
      width rows hc base hb n entry
  have excluded := profile_not_zero width rows hc base hb n e a b c d prior
  have chosen := filter_selected _ _ _ _ prior.selected excluded
  have m : Terminal0SixEarly.second5 n a.val c.val d.val=10 := by
    rcases chosen with h | h <;> exact h.2.2.2
  have q5 : (rows.getD (base+5) []).take 2=[7,10] := by
    simpa only [m] using prior.prior.q5
  exact ⟨e,a,b,c,d,⟨prior,excluded,chosen,q5⟩⟩

theorem caps_next_base_six_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2,
      BaseProfile width rows ((base+80)%240) n e a b c d := by
  exact caps_base_six_two_profile width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb) n entry

theorem caps_base_six_fourth_two_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    n∈[1,10] ∧ (rows.getD (base+5) []).take 2=[7,10] := by
  obtain ⟨e,a,b,c,d,p⟩ := caps_base_six_two_profile width rows hc base hb n entry
  refine ⟨?_,p.phase5_ten⟩
  have chosen := p.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h <;> omega

/-- The complete original73 incoming, shifted, fifth-column and
next-six return history is retained together with the exact same
five early witnesses. No new width, carry or source premise is added. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w z : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal73ElevenNextSixRefined.ActualProfile
    width rows base w z a b c d e f g j0 j1 j2 j3 j4
  early : BaseProfile width rows ((base+80)%240)
    ((rows.getD ((base+80)%240) []).getD 3 0) j0 j1 j2 j3 j4

theorem caps_phase73_eleven_next_six_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    ∃ w z : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w z a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,prior⟩ :=
    Terminal73ElevenNextSixRefined.caps_phase73_eleven_next_six_three_profile
      width rows hc base hb entry nextSix
  have allowed := PrefixNextBaseTransport.nextBase_allowed base hb
  have excluded := profile_not_zero width rows hc
    (PrefixNextBaseTransport.nextBase base) allowed
    _ j0 j1 j2 j3 j4 prior.early
  have chosen := filter_selected _ _ _ _ prior.early.selected excluded
  have m : Terminal0SixEarly.second5
      ((rows.getD ((base+80)%240) []).getD 3 0) j1.val j3.val j4.val=10 := by
    rcases chosen with h | h <;> exact h.2.2.2
  have q5 : (rows.getD (((base+80)%240)+5) []).take 2=[7,10] := by
    simpa only [m] using prior.early.prior.q5
  exact ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,
    ⟨prior,⟨prior.early,excluded,chosen,q5⟩⟩⟩

theorem caps_phase73_eleven_next_six_fourth_two_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    (rows.getD ((base+80)%240) []).getD 3 0∈[1,10] ∧
      (rows.getD (((base+80)%240)+5) []).take 2=[7,10] := by
  obtain ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,p⟩ :=
    caps_phase73_eleven_next_six_two_profile width rows hc base hb entry nextSix
  refine ⟨?_,p.early.phase5_ten⟩
  have chosen := p.early.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h <;> omega

#print axioms filter_selected
#print axioms profile_not_zero
#print axioms caps_base_six_two_profile
#print axioms caps_next_base_six_two_profile
#print axioms caps_base_six_fourth_two_values
#print axioms caps_phase73_eleven_next_six_two_profile
#print axioms caps_phase73_eleven_next_six_fourth_two_values
end W20ScalarT240.Terminal73ElevenNextSixTwo
