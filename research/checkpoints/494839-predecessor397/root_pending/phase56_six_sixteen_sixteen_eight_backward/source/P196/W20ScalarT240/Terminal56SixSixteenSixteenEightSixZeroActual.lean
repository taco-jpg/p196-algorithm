import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightIncomingActual
import P196.W20ScalarT240.Terminal61FourteenFiveNineClosedActual
import P196.W20ScalarT240.Terminal61FourteenSixZeroProfileActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSixZero
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
private abbrev actual_edge := p196EightIncomingEdge
private abbrev take_value := p196EightIncomingTakeValue
private abbrev take_succ_getD := p196EightIncomingExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d e f : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenEightIncoming.ActualProfile
    width rows base a b c d e f
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,6,0]
  fone : f.val=1
  later65 : ∃ A B C D E : Fin 2,
    Terminal61FourteenSixZeroProfile.ActualProfile width rows base A B C D E

theorem caps_phase56_six_sixteen_sixteen_eight_six_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ a b c d e f : Fin 2, ActualProfile width rows base a b c d e f := by
  obtain ⟨a,b,c,d,e,f,p⟩ :=
    Terminal56SixSixteenSixteenEightIncoming.caps_phase56_six_sixteen_sixteen_eight_incoming_profile
      width rows hc base hb h56 h16 hSixteen hEight
  obtain ⟨F,G,H,future⟩ := p.prior
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (by omega))
  have hw8 := future.width_eight
  have fifth : (rows.getD (base+61) []).getD 4 0=5+H.val :=
    take_value _ _ 5 4 (by decide) future.q61
  have six : (rows.getD (base+61) []).take 6=
      [7,6,8,14,(rows.getD (base+61) []).getD 4 0,
        (rows.getD (base+61) []).getD 5 0] := by
    rw [take_succ_getD _ 5 (by rw [ports61.1]; omega),future.q61,←fifth]
    rfl
  have pair := p.pair61
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
  have entry : (rows.getD (base+61) []).take 6=[7,6,8,14,6,0] := by
    rcases pair with first | second
    · have forbidden : (rows.getD (base+61) []).take 6=[7,6,8,14,5,9] := by
        simpa only [first.1,first.2] using six
      exact False.elim
        (Terminal61FourteenFiveNineClosed.caps_phase61_fourteen_five_nine_excluded
          width rows hc base hb forbidden)
    · simpa only [second.1,second.2] using six
  have sixth : (rows.getD (base+61) []).getD 5 0=0 :=
    take_value _ _ 6 5 (by decide) entry
  have image := (take_value _ _ 6 5 (by decide) p.image61).trans
    (Terminal56SixSixteenSixteenEightIncoming.coordinate60 9 f.val)
  have lastZero : (9+1)%10+(9+(9+f.val)/10)%10=0 := image.symm.trans sixth
  have fOne : f.val=1 := by
    have bound := f.isLt
    by_cases zero : f.val=0
    · have bad : 9=0 := by simpa only [zero] using lastZero
      omega
    · omega
  exact ⟨a,b,c,d,e,f,⟨p,entry,fOne,
    Terminal61FourteenSixZeroProfile.caps_phase61_fourteen_six_zero_profile
      width rows hc base hb entry⟩⟩

theorem caps_phase56_six_sixteen_sixteen_eight_joint
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    (rows.getD (base+61) []).take 6=[7,6,8,14,6,0] ∧
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6,
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6,
      (rows.getD (base+65) []).getD 4 0)∈[(0,1,6),(1,0,7),(1,1,8)] := by
  obtain ⟨a,b,c,d,e,f,p⟩ := caps_phase56_six_sixteen_sixteen_eight_six_zero_profile
    width rows hc base hb h56 h16 hSixteen hEight
  exact ⟨p.q61,Terminal61FourteenSixZeroProfile.caps_phase61_fourteen_six_zero_joint
    width rows hc base hb p.q61⟩

#print axioms caps_phase56_six_sixteen_sixteen_eight_six_zero_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_joint
end W20ScalarT240.Terminal56SixSixteenSixteenEightSixZero
