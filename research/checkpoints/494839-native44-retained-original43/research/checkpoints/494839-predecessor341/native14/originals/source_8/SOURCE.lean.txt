import P196.W20ScalarT240.Terminal33HighRefined
import P196.W20ScalarT240.Terminal41TripleFutureActual
import P196.W20ScalarT240.PrefixWindowNoWidth

namespace W20ScalarT240.Terminal33HighFortyFiveReused
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : base+45<240 := by omega

private theorem selected_third (x a c : Nat)
    (hx : x=4 ∨ x=5 ∨ x=6) (hc : c<2)
    (h : (x=1+2*c ∧ a=0) ∨ (x=5+2*c ∧ a=1)) :
    x=5 ∧ a=1 ∧ c=0 := by
  rcases h with ⟨h,_⟩ | ⟨h,ha⟩ <;> omega

private theorem phase45_nine_seven_thirds (q : List Nat)
    (h : q∈PrefixWindow45.triples45) (hp : q.take 2=[9,7]) :
    q.getD 2 0∈[2,3,4,6,7] := by
  simp only [PrefixWindow45.triples45,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

/-- Direct consumer of the accepted CP284 triple profile. The original33
history and all actual41..45 inlets remain available in full. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal33HighRefined.RefinedProfile rows base
  future : ∃ u w : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
    Terminal41TripleFuture.ActualProfile rows base u w x a b c d h
  q41 : (rows.getD (base+41) []).take 3=[2,4,5]
  q42 : (rows.getD (base+42) []).take 3=[4,8,11]
  q43 : (rows.getD (base+43) []).take 3=[11,12,10]
  q44 : (rows.getD (base+44) []).take 3=[3,6,1]
  q45 : (rows.getD (base+45) []).take 2=[9,7]
  cut41_two : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=0
  cut43_two : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1
  cut41_three : highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=1
  cut43_three : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0
  cut47_two : highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1
  triples45 : (rows.getD (base+45) []).take 3∈PrefixWindow45.triples45
  third45 : (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7]

theorem caps_phase33_high_forty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ActualProfile rows base := by
  have prior := Terminal33HighRefined.caps_phase33_high_refined_profile
    width rows hc base hb entry
  obtain ⟨u,w,x,a,b,c,d,h,p⟩ :=
    Terminal41TripleFuture.caps_phase41_triple_profile width rows hc base hb
  have w1 : w.val=1 := p.wcut.trans prior.cut43
  have source : x.val=4 ∨ x.val=5 ∨ x.val=6 := by
    have hs := prior.third41
    rw [←p.xval] at hs
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hs
  have tail := p.reduced.2.2
  rcases tail with tail | tail | tail
  · have bad : (0:Nat)=1 := tail.1.symm.trans w1
    exact False.elim (by cases bad)
  · have bad : (0:Nat)=1 := tail.1.symm.trans w1
    exact False.elim (by cases bad)
  · obtain ⟨u0,_,h1,choice,q43,q44,q45⟩ := tail
    have fixed := selected_third x.val a.val c.val source c.isLt choice
    have q41 : (rows.getD (base+41) []).take 3=[2,4,5] := by
      simpa only [u0,w1,fixed.1] using p.q41
    have q42 : (rows.getD (base+42) []).take 3=[4,8,11] := by
      simpa only [u0,w1,fixed.1,fixed.2.1] using p.reduced.2.1
    have fixed43 : (rows.getD (base+43) []).take 3=[11,12,10] := by
      simpa only [fixed.2.2] using q43
    have fixed44 : (rows.getD (base+44) []).take 3=[3,6,1] := by
      simpa only [fixed.2.2] using q44
    have triples45 := PrefixWindow45.caps_phase45_triples_of_caps width rows hc
      (base+45) (phase_lt base hb)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    have crop45 : ((rows.getD (base+45) []).take 3).take 2=[9,7] := by
      simpa only [List.take_take] using q45
    have third45 : (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] := by
      have selected := phase45_nine_seven_thirds _ triples45 crop45
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (show 2<3 from by decide)] using selected
    exact {
      prior := prior
      future := ⟨u,w,x,a,b,c,d,h,p⟩
      q41 := q41
      q42 := q42
      q43 := fixed43
      q44 := fixed44
      q45 := q45
      cut41_two := p.ucut.symm.trans u0
      cut43_two := p.wcut.symm.trans w1
      cut41_three := p.acut.symm.trans fixed.2.1
      cut43_three := p.ccut.symm.trans fixed.2.2
      cut47_two := p.hcut.symm.trans h1
      triples45 := triples45
      third45 := third45
    }

theorem caps_phase33_high_forty_five_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+41) []).take 3=[2,4,5] ∧
    (rows.getD (base+45) []).take 2=[9,7] ∧
    (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] ∧
    highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3=0 ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1 ∧
    highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1 := by
  have p := caps_phase33_high_forty_five_profile width rows hc base hb entry
  exact ⟨p.q41,p.q45,p.third45,p.cut41_three,p.cut43_three,
    p.prior.cut39,p.cut43_two,p.cut47_two⟩

#print axioms caps_phase33_high_forty_five_profile
#print axioms caps_phase33_high_forty_five_values
end W20ScalarT240.Terminal33HighFortyFiveReused
