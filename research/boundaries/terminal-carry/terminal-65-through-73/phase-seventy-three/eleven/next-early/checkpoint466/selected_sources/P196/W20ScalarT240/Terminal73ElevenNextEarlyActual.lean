import P196.W20ScalarT240.Terminal78NextOneFourthActual
import P196.W20ScalarT240.Terminal0OneLargeFourthRefinedActual

namespace W20ScalarT240.Terminal73ElevenNextEarly
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private abbrev take_succ_getD := p196LateLowerTakeSucc

/-- The original73 incoming/late profile and the complete six-port
early profile are both retained. The five early witnesses are independent
of the seven older phase73..79 witnesses. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d e f g j0 j1 j2 j3 j4 : Fin 2) : Prop where
  prior : Terminal78NextOneFourth.ActualProfile width rows base w a b c d e f g
  next_one : (rows.getD ((base+80)%240) []).getD 2 0=1
  next_literal : (rows.getD ((base+80)%240) []).take 4=
    [17,3,1,(rows.getD ((base+80)%240) []).getD 3 0]
  early : Terminal0OneLargeFourthRefined.RefinedProfile
    width rows ((base+80)%240) ((rows.getD ((base+80)%240) []).getD 3 0)
    j0 j1 j2 j3 j4

theorem caps_phase73_eleven_next_one_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    ∃ w : Fin 19, ∃ a b c d e f g j0 j1 j2 j3 j4 : Fin 2,
      ActualProfile width rows base w a b c d e f g j0 j1 j2 j3 j4 := by
  obtain ⟨w,a,b,c,d,e,f,g,prior⟩ :=
    Terminal78NextOneFourth.caps_phase73_eleven_next_one_fourth_profile
      width rows hc base hb entry
  have bounds := prior.next_one_fourth_range nextOne
  have hw4 : 4≤width :=
    Nat.le_trans (by decide : 4≤5) prior.prior.prior.width_five
  have len := (caps_head_data width rows hc ((base+80)%240)
    (Nat.mod_lt _ (by decide))).source_length
  have next3 : (rows.getD ((base+80)%240) []).take 3=[17,3,1] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 2++
          [(rows.getD ((base+80)%240) []).getD 2 0] :=
        take_succ_getD _ 2 (by rw [len]; omega)
      _ = [17,3,1] := by
        simp only [prior.prior.next_pair,nextOne,List.cons_append,List.nil_append]
  have next4 : (rows.getD ((base+80)%240) []).take 4=
      [17,3,1,(rows.getD ((base+80)%240) []).getD 3 0] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3++
          [(rows.getD ((base+80)%240) []).getD 3 0] :=
        take_succ_getD _ 3 (by rw [len]; omega)
      _ = [17,3,1,(rows.getD ((base+80)%240) []).getD 3 0] := by
        simp only [next3,List.cons_append,List.nil_append]
  obtain ⟨j0,j1,j2,j3,j4,early⟩ :=
    Terminal0OneLargeFourthRefined.caps_next_base_one_large_fourth_refined_profile
      width rows hc base hb _ bounds.1 bounds.2 next4
  exact ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,⟨prior,nextOne,next4,early⟩⟩

theorem caps_phase73_eleven_next_one_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    (rows.getD ((base+80)%240) []).getD 3 0∈[13,14,15,16] := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,p⟩ :=
    caps_phase73_eleven_next_one_early_profile width rows hc base hb entry nextOne
  exact Terminal0OneLargeFourth.selected_values _ _ _ _ p.early.prior.selected

theorem caps_phase73_eleven_next_one_phase1_cut_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,11])
    (nextOne : (rows.getD ((base+80)%240) []).getD 2 0=1) :
    highCarryAt (rows.getD (((base+80)%240)+1) [])
      (scalarCarry (((base+80)%240)+1)) 3=1 := by
  obtain ⟨w,a,b,c,d,e,f,g,j0,j1,j2,j3,j4,p⟩ :=
    caps_phase73_eleven_next_one_early_profile width rows hc base hb entry nextOne
  exact p.early.phase1_cut3_one

#print axioms caps_phase73_eleven_next_one_early_profile
#print axioms caps_phase73_eleven_next_one_fourth_values
#print axioms caps_phase73_eleven_next_one_phase1_cut_three
end W20ScalarT240.Terminal73ElevenNextEarly
