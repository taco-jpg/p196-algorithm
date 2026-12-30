import P196.W20ScalarT240.Terminal25ZeroClosedActual
import P196.W20ScalarT240.Terminal13SevenReturnIncomingPorts
import P196.W20ScalarT240.Terminal33HighFortyFiveReusedActual

namespace W20ScalarT240.Terminal13TwelveSixJoined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure ActualProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  residual : Terminal13TwelveSixReturnResidual.ActualProfile rows base k11
  backward : Terminal13SevenReturnIncomingPorts.BackwardProfile rows base k11
  future : Terminal33HighFortyFiveReused.ActualProfile rows base
  q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,7]
  q33 : (rows.getD (base+33) []).take 4=[10,1,2,11]
  fifth29 : (rows.getD (base+29) []).getD 4 0=8
  cut25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1

theorem caps_original_joined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧ ActualProfile rows base k11 := by
  obtain ⟨hw11,residual,q25,c25,c27,c29,v29,q33⟩ :=
    Terminal25ZeroClosed.caps_original_return_only_seven
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have seven : (rows.getD (base+25) []).getD 5 0=7 :=
    take_value _ _ 6 5 (by decide) q25
  obtain ⟨hw12,backward⟩ :=
    Terminal13SevenReturnIncomingPorts.caps_original_seven_backward_profile
      width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth seven
  have future := Terminal33HighFortyFiveReused.caps_phase33_high_forty_five_profile
    width rows hc base hb q33
  exact ⟨hw12,{
    residual := residual
    backward := backward
    future := future
    q25 := q25
    q33 := q33
    fifth29 := v29
    cut25 := c25
    cut27 := c27
    cut29 := c29 }⟩

theorem caps_original_joined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6) :
    12≤width ∧
    (rows.getD (base+13) []).take 10=[8,6,6,8,7,11,9,12,6,6] ∧
    (rows.getD (base+25) []).take 6=[8,12,10,1,1,7] ∧
    (rows.getD (base+33) []).take 4=[10,1,2,11] ∧
    (rows.getD (base+41) []).take 3=[2,4,5] ∧
    (rows.getD (base+45) []).take 2=[9,7] ∧
    (rows.getD (base+45) []).getD 2 0∈[2,3,4,6,7] ∧
    highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1 := by
  obtain ⟨hw,p⟩ := caps_original_joined_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  exact ⟨hw,p.backward.q13,p.q25,p.q33,p.future.q41,p.future.q45,
    p.future.third45,p.future.cut47_two⟩

theorem caps_original_width_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hw11 : width≤11) : False := by
  have lower := (caps_original_joined_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth).1
  omega

#print axioms caps_original_joined_profile
#print axioms caps_original_joined_ports
#print axioms caps_original_width_eleven_excluded
end W20ScalarT240.Terminal13TwelveSixJoined
