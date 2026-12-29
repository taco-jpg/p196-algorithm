import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196EightFutureForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196EightFutureTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev actual_forward := p196EightFutureForward
private abbrev take_value := p196EightFutureTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (F G H : Fin 2) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19)
      (a b c A B C D E : Fin 2),
    Terminal56SixSixteenSixteenSeventh.ActualProfile
      width rows base j x y u t p s k a b c A B C D E
  width_eight : 8≤width
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,8]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,16]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,14]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,9]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,9]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,15,9]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,5+H.val]
  cut55_seven : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0
  Fcut : F.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  Gcut : G.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  Hcut : H.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  Fzero : F.val=0
  Gone : G.val=1

theorem caps_phase56_six_sixteen_sixteen_eight_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    ∃ F G H : Fin 2, ActualProfile width rows base F G H := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩ :=
    Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile
      width rows hc base hb h56 h16 hSixteen
  have incoming := history.columns.boundary.incoming
  have pEight : p.val=8 := incoming.pval.trans hEight
  have selected := source_eight p.val C.val s.val D.val k.val
    (Nat.le_of_lt_succ D.isLt) pEight history.columns.ports55.2.2
    incoming.incoming_image incoming.formula57
  have eZero : E.val=0 := history.columns.future.2.2.2 selected.2.2
  have hw8 : 8≤width := history.columns.boundary.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,8] := by
    simpa only [pEight] using incoming.q55
  have q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,16] := by
    simpa only [selected.2.1] using incoming.q56
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,14] := by
    simpa only [selected.2.2] using incoming.q57
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,9] := by
    calc
      _ = (step 57 [8,9,7,8,14,k.val] E.val).take 6 := history.columns.q58
      _ = [16,18,14,17,9,9] := by
        rw [selected.2.2,eZero]
        exact row58_literal
  obtain ⟨F,Fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59raw : (rows.getD (base+59) []).take 6=row59 F := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) F.val).take 6 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨G,Gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60raw : (rows.getD (base+60) []).take 6=row60 F G := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) G.val).take 6 at out59
    rw [q59raw] at out59
    exact out59
  obtain ⟨H,Hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61raw : (rows.getD (base+61) []).take 5=row61 F G H := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) H.val).take 5 at out60
    rw [q60raw] at out60
    exact out60
  have fourth61 : (rows.getD (base+61) []).getD 3 0=14 := by
    obtain ⟨u0,y0,t0,a0,b0,c0,d0,e0,f0,g0,h0,oldOut,bZero,cOne,entry61⟩ :=
      history.columns.boundary.outgoing
    simpa using take_value _ _ 4 3 (by decide) entry61
  have gate : (row61 F G H).getD 3 0=14 :=
    (take_value _ _ 5 3 (by decide) q61raw).symm.trans fourth61
  have chosen := future_certificate F G H gate
  exact ⟨F,G,H,{
    prior := ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩
    width_eight := hw8
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59raw.trans chosen.2.2.1
    q60 := q60raw.trans chosen.2.2.2.1
    q61 := q61raw.trans chosen.2.2.2.2
    cut55_seven := incoming.Ccut.symm.trans selected.1
    cut57_six := incoming.Ecut.symm.trans eZero
    Fcut := Fcut
    Gcut := Gcut
    Hcut := Hcut
    Fzero := chosen.1
    Gone := chosen.2.1 }⟩

theorem caps_phase56_six_sixteen_sixteen_eight_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1 ∧
      (rows.getD (base+61) []).getD 4 0∈[5,6] := by
  obtain ⟨F,G,H,p⟩ := caps_phase56_six_sixteen_sixteen_eight_future_profile
    width rows hc base hb h56 h16 hSixteen hEight
  refine ⟨p.Fcut.symm.trans p.Fzero,p.Gcut.symm.trans p.Gone,?_⟩
  have val : (rows.getD (base+61) []).getD 4 0=5+H.val := by
    simpa using take_value _ _ 5 4 (by decide) p.q61
  have hbH : H.val≤1 := Nat.le_of_lt_succ H.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms caps_phase56_six_sixteen_sixteen_eight_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_eight_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenEightFuture
