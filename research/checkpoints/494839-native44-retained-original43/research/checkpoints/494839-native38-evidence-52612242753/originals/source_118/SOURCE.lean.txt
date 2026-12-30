import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenThreeFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
import P196.W20ScalarT240.Terminal61EightHighFifthActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenThreeFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196ThreeFutureForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196ThreeFutureCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
elab "p196ThreeFutureTakeValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev actual_forward := p196ThreeFutureForward
private abbrev actual_cut := p196ThreeFutureCut
private abbrev take_value := p196ThreeFutureTakeValue

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (F G H K : Fin 2) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19)
      (a b c A B C D E : Fin 2),
    Terminal56SixSixteenSixteenSeventh.ActualProfile
      width rows base j x y u t p s k a b c A B C D E ∧
      SourcePort j.val x.val y.val A.val b.val t.val
  high61 : ∃ (w x : Fin 19) (a b c d k : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k
  width_eight : 8≤width
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,3]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,7]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,14]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,9]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,9]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,9]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6+H.val]
  cut55_seven : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0
  Fcut : F.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  Gcut : G.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  Hcut : H.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  Kcut : K.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  Fzero : F.val=0
  Gone : G.val=1
  cut61_four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0

theorem caps_phase56_six_sixteen_sixteen_three_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hThree : (rows.getD (base+55) []).getD 6 0=3) :
    ∃ F G H K : Fin 2, ActualProfile width rows base F G H K := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩ :=
    Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile
      width rows hc base hb h56 h16 hSixteen
  have incoming := history.columns.boundary.incoming
  have pThree : p.val=3 := incoming.pval.trans hThree
  have source := source_three p.val C.val s.val D.val k.val
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    pThree incoming.incoming_image incoming.formula57
  have hw8 : 8≤width := history.columns.boundary.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤8) hw8
  obtain ⟨u0,y0,t0,a0,b0,c0,d0,e0,f0,g0,h0,oldOut,bZero,cOne,entry61⟩ :=
    history.columns.boundary.outgoing
  obtain ⟨w61,x61,A61,B62,C63,D64,K65,high⟩ := oldOut.high_history
  have fourth61 : (rows.getD (base+61) []).getD 3 0=14 := by
    simpa using take_value _ _ 4 3 (by decide) entry61
  have cut61zero : highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 4=0 := by
    have selected := high.selected
    rw [fourth61] at selected
    simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    omega
  obtain ⟨F,Fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+59) []).take 6=
    (step 58 ((rows.getD (base+58) []).take 6) F.val).take 6 at out58
  obtain ⟨G,Gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+60) []).take 6=
    (step 59 ((rows.getD (base+59) []).take 6) G.val).take 6 at out59
  obtain ⟨H,Hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+61) []).take 5=
    (step 60 ((rows.getD (base+60) []).take 6) H.val).take 5 at out60
  have Cone : C.val=1 := by
    have bound := C.isLt
    have casesC : C.val=0 ∨ C.val=1 := by omega
    rcases casesC with Czero | Cone
    · have k13 : k.val=13 := by omega
      have q58low : (rows.getD (base+58) []).take 6=low58 E := by
        simpa only [k13,low58] using history.columns.q58
      have q59low : (rows.getD (base+59) []).take 6=low59 E F := by
        simpa only [q58low,low59] using out58
      have q60low : (rows.getD (base+60) []).take 6=low60 E F G := by
        simpa only [q59low,low60] using out59
      have q61low : (rows.getD (base+61) []).take 5=low61 E F G H := by
        simpa only [q60low,low61] using out60
      have rec61 := actual_cut width rows hc (base+61) (by omega)
        4 hw5 _ q61low A61 high.acut
      exact False.elim (low_cut_impossible E F G H A61 (rec61.symm.trans cut61zero))
    · exact Cone
  have sSeven : s.val=7 := by omega
  have kFourteen : k.val=14 := by omega
  have Ezero : E.val=0 := history.columns.future.2.2.2 kFourteen
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,9] := by
    calc
      _ = (step 57 [8,9,7,8,14,k.val] E.val).take 6 := history.columns.q58
      _ = [16,18,14,17,9,9] := by
        rw [kFourteen,Ezero]
        exact Terminal56SixSixteenSixteenEightFuture.row58_literal
  have q59raw : (rows.getD (base+59) []).take 6=
      Terminal56SixSixteenSixteenEightFuture.row59 F := by
    simpa only [q58,Terminal56SixSixteenSixteenEightFuture.row59] using out58
  have q60raw : (rows.getD (base+60) []).take 6=
      Terminal56SixSixteenSixteenEightFuture.row60 F G := by
    simpa only [q59raw,Terminal56SixSixteenSixteenEightFuture.row60] using out59
  have q61raw : (rows.getD (base+61) []).take 5=
      Terminal56SixSixteenSixteenEightFuture.row61 F G H := by
    simpa only [q60raw,Terminal56SixSixteenSixteenEightFuture.row61] using out60
  have gate : (Terminal56SixSixteenSixteenEightFuture.row61 F G H).getD 3 0=14 :=
    (take_value _ _ 5 3 (by decide) q61raw).symm.trans fourth61
  have chosen := Terminal56SixSixteenSixteenEightFuture.future_certificate F G H gate
  have selected :
      ((j.val=0 ∨ j.val=2) ∧
        ((x.val=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven
          y.val A.val b.val t.val p.val C.val) ∨
         (x.val=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen
          y.val A.val b.val t.val p.val C.val))) ∨
      (j.val=1 ∧ x.val=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle
        y.val A.val b.val t.val p.val C.val) := by
    rcases history.selected with outer | ⟨hj,hx,middle,_⟩
    · exact Or.inl outer
    · exact Or.inr ⟨hj,hx,middle⟩
  have sourcePorts := selected_three j.val x.val y.val A.val b.val t.val p.val C.val
    pThree selected
  exact ⟨F,G,H,A61,{
    prior := ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history,sourcePorts⟩
    high61 := ⟨w61,x61,A61,B62,C63,D64,K65,high⟩
    width_eight := hw8
    q55 := by simpa only [pThree] using incoming.q55
    q56 := by simpa only [sSeven] using incoming.q56
    q57 := by simpa only [kFourteen] using incoming.q57
    q58 := q58
    q59 := q59raw.trans chosen.2.2.1
    q60 := q60raw.trans chosen.2.2.2.1
    q61 := q61raw.trans chosen.2.2.2.2
    cut55_seven := incoming.Ccut.symm.trans Cone
    cut57_six := incoming.Ecut.symm.trans Ezero
    Fcut := Fcut
    Gcut := Gcut
    Hcut := Hcut
    Kcut := high.acut
    Fzero := chosen.1
    Gone := chosen.2.1
    cut61_four := cut61zero }⟩

theorem caps_phase56_six_sixteen_sixteen_three_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hThree : (rows.getD (base+55) []).getD 6 0=3) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0 ∧
    (rows.getD (base+61) []).getD 4 0∈[6,7] := by
  obtain ⟨F,G,H,K,p⟩ := caps_phase56_six_sixteen_sixteen_three_future_profile
    width rows hc base hb h56 h16 hSixteen hThree
  refine ⟨p.cut55_seven,p.cut57_six,?_⟩
  have value : (rows.getD (base+61) []).getD 4 0=6+H.val := by
    simpa using take_value _ _ 5 4 (by decide) p.q61
  have bound := H.isLt
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms caps_phase56_six_sixteen_sixteen_three_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_three_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenThreeFuture
