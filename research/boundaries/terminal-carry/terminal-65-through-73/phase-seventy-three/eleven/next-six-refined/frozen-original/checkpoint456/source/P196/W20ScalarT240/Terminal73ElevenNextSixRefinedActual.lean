import P196.W20ScalarT240.Terminal0SixEarlyActual
import P196.W20ScalarT240.Terminal2SeventeenClosedActual
import P196.W20ScalarT240.Terminal73ElevenFifthActual

namespace W20ScalarT240.Terminal73ElevenNextSixRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_succ_getD := p196LateLowerTakeSucc

def Selected (n a c m : Nat) : Prop :=
  (n=0 ∧ a=0 ∧ c=0 ∧ m=14) ∨
  (n=1 ∧ a=0 ∧ c=1 ∧ m=10) ∨
  (n=10 ∧ a=0 ∧ c=1 ∧ m=10)

theorem filter_selected (n a c m : Nat)
    (prior : Terminal0SixEarly.RefinedSelected n a c m)
    (notTwo : n≠2) (notEleven : n≠11) : Selected n a c m := by
  rcases prior with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact False.elim (notTwo h.1)
  · exact Or.inr (Or.inr h)
  · exact False.elim (notEleven h.1)

theorem profile_not_two_or_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (e a b c d : Fin 2)
    (prior : Terminal0SixEarly.ActualProfile width rows base n e a b c d) :
    n≠2 ∧ n≠11 := by
  have carry : a.val=0 := Terminal0SixEarly.selected_carry _ _ _ _ prior.selected
  have exclude : n=2 ∨ n=11 → False := by
    intro bad
    have q2 : (rows.getD (base+2) []).take 3=[3,9,17] := by
      rcases bad with two | eleven
      · simpa only [two,carry,Terminal0SixEarly.third2,Terminal0SixEarly.third1]
          using prior.q2
      · simpa only [eleven,carry,Terminal0SixEarly.third2,Terminal0SixEarly.third1]
          using prior.q2
    exact Terminal2SeventeenClosed.caps_phase2_seventeen_excluded
      width rows hc base hb q2
  exact ⟨fun h => exclude (Or.inl h),fun h => exclude (Or.inr h)⟩

/-- The complete early history remains present, including five actual
edges, five distinct cuts, all three older cut2 links and the source
choice. Only the two cases reaching the shared phase2 obstruction are
removed. No new source width, carry or terminal premise is introduced. -/
structure BaseProfile (width : Nat) (rows : List (List Nat)) (base n : Nat)
    (e a b c d : Fin 2) : Prop where
  prior : Terminal0SixEarly.ActualProfile width rows base n e a b c d
  not_two : n≠2
  not_eleven : n≠11
  selected : Selected n a.val c.val (Terminal0SixEarly.second5 n a.val c.val d.val)

theorem caps_base_six_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2, BaseProfile width rows base n e a b c d := by
  obtain ⟨e,a,b,c,d,prior⟩ :=
    Terminal0SixEarly.caps_base_six_early_profile width rows hc base hb n entry
  have excluded := profile_not_two_or_eleven width rows hc base hb n e a b c d prior
  exact ⟨e,a,b,c,d,⟨prior,excluded.1,excluded.2,
    filter_selected _ _ _ _ prior.refined excluded.1 excluded.2⟩⟩

theorem caps_next_base_six_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD ((base+80)%240) []).take 4=[17,3,6,n]) :
    ∃ e a b c d : Fin 2,
      BaseProfile width rows ((base+80)%240) n e a b c d := by
  exact caps_base_six_three_profile width rows hc
    (PrefixNextBaseTransport.nextBase base)
    (PrefixNextBaseTransport.nextBase_allowed base hb) n entry

theorem caps_base_six_fourth_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (n : Nat) (entry : (rows.getD base []).take 4=[17,3,6,n]) :
    n∈[0,1,10] := by
  obtain ⟨e,a,b,c,d,p⟩ := caps_base_six_three_profile width rows hc base hb n entry
  have chosen := p.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h | h <;> omega

/-- Both complete histories are retained: the original73 incoming,
shifted and fifth-column profile, and the wrapped next-base early profile.
The seven late witnesses and five early witnesses remain separate. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w z : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal73ElevenFifth.ActualProfile width rows base w z a b c d e f g
  next_six : (rows.getD ((base+80)%240) []).getD 2 0=6
  next_literal : (rows.getD ((base+80)%240) []).take 4=
    [17,3,6,(rows.getD ((base+80)%240) []).getD 3 0]
  early : BaseProfile width rows ((base+80)%240)
    ((rows.getD ((base+80)%240) []).getD 3 0) j0 j1 j2 j3 j4

theorem caps_phase73_eleven_next_six_three_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    ∃ w z : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w z a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,z,a,b,c,d,e,f,g,prior⟩ :=
    Terminal73ElevenFifth.caps_phase73_eleven_fifth_profile
      width rows hc base hb entry
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) prior.width_five
  have len := (caps_head_data width rows hc ((base+80)%240)
    (Nat.mod_lt _ (by decide))).source_length
  have next3 : (rows.getD ((base+80)%240) []).take 3=[17,3,6] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 2++
          [(rows.getD ((base+80)%240) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [len]; omega)
      _ = [17,3,6] := by
        simp only [prior.next_pair,nextSix,List.cons_append,List.nil_append]
  have next4 : (rows.getD ((base+80)%240) []).take 4=
      [17,3,6,(rows.getD ((base+80)%240) []).getD 3 0] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3++
          [(rows.getD ((base+80)%240) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [len]; omega)
      _ = [17,3,6,(rows.getD ((base+80)%240) []).getD 3 0] := by
        simp only [next3,List.cons_append,List.nil_append]
  obtain ⟨j0,j1,j2,j3,j4,early⟩ :=
    caps_next_base_six_three_profile width rows hc base hb _ next4
  exact ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,⟨prior,nextSix,next4,early⟩⟩

theorem caps_phase73_eleven_next_six_fourth_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    (rows.getD ((base+80)%240) []).getD 3 0∈[0,1,10] := by
  obtain ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,p⟩ :=
    caps_phase73_eleven_next_six_three_profile width rows hc base hb entry nextSix
  have chosen := p.early.selected
  simp only [Selected] at chosen
  simp only [List.mem_cons,List.mem_singleton]
  rcases chosen with h | h | h <;> omega

theorem caps_phase73_eleven_next_six_phase1_cut_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextSix : (rows.getD ((base+80)%240) []).getD 2 0=6) :
    highCarryAt (rows.getD (((base+80)%240)+1) [])
      (scalarCarry (((base+80)%240)+1)) 3=0 := by
  obtain ⟨w,z,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,p⟩ :=
    caps_phase73_eleven_next_six_three_profile width rows hc base hb entry nextSix
  exact p.early.prior.phase1_cut3_zero

#print axioms filter_selected
#print axioms profile_not_two_or_eleven
#print axioms caps_base_six_three_profile
#print axioms caps_next_base_six_three_profile
#print axioms caps_base_six_fourth_three_values
#print axioms caps_phase73_eleven_next_six_three_profile
#print axioms caps_phase73_eleven_next_six_fourth_three_values
#print axioms caps_phase73_eleven_next_six_phase1_cut_three
end W20ScalarT240.Terminal73ElevenNextSixRefined
