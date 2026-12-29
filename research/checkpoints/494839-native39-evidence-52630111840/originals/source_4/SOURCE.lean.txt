import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoFutureActual
import P196.W20ScalarT240.Terminal61FourteenSixSevenActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveSixFutureForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196FiveSixFutureCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
elab "p196FiveSixFutureValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
private abbrev actual_forward := p196FiveSixFutureForward
private abbrev actual_cut := p196FiveSixFutureCut
private abbrev take_value := p196FiveSixFutureValue

structure ForwardProfile (width : Nat) (rows : List (List Nat)) (base k : Nat)
    (E F G H A61 : Fin 2) : Prop where
  q58 : (rows.getD (base+58) []).take 6=row58 k E
  q59 : (rows.getD (base+59) []).take 6=row59 k E F
  q60 : (rows.getD (base+60) []).take 6=row60 k E F G
  q61 : (rows.getD (base+61) []).take 5=row61 k E F G H
  Fcut : F.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  Gcut : G.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  Hcut : H.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  Acut : A61.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  cut61_four : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0
  gate : ((row61 k E F G H).getD 4 0+A61.val)/10=0
  high : ∃ (w z : Fin 19) (b c d r : Fin 2),
    Terminal61EightHighFifth.ActualProfile width rows base w z A61 b c d r ∧ w.val=14

private theorem forward_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (j : Fin 3) (x y u t p s k : Fin 19) (a b c A B C D E : Fin 2)
    (history : Terminal56SixSixteenSixteenSeventh.ActualProfile
      width rows base j x y u t p s k a b c A B C D E) :
    ∃ F G H A61 : Fin 2, ForwardProfile width rows base k.val E F G H A61 := by
  have hw8 := history.columns.boundary.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤8) hw8
  obtain ⟨u0,y0,t0,a0,b0,c0,d0,e0,f0,g0,h0,oldOut,_,_,entry61⟩ :=
    history.columns.boundary.outgoing
  obtain ⟨w,z,A61,B62,C63,D64,K65,high⟩ := oldOut.high_history
  have fourth61 : (rows.getD (base+61) []).getD 3 0=14 :=
    take_value _ _ 4 3 (by decide) entry61
  have w14 : w.val=14 := high.wval.trans fourth61
  have cut61zero : highCarryAt (rows.getD (base+61) [])
      (scalarCarry (base+61)) 4=0 := by
    have selected := high.selected
    rw [fourth61] at selected
    simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    omega
  have q58 : (rows.getD (base+58) []).take 6=row58 k.val E := history.columns.q58
  obtain ⟨F,Fcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+59) []).take 6=
    (step 58 ((rows.getD (base+58) []).take 6) F.val).take 6 at out58
  have q59 : (rows.getD (base+59) []).take 6=row59 k.val E F := by
    simpa only [q58,row59] using out58
  obtain ⟨G,Gcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+60) []).take 6=
    (step 59 ((rows.getD (base+59) []).take 6) G.val).take 6 at out59
  have q60 : (rows.getD (base+60) []).take 6=row60 k.val E F G := by
    simpa only [q59,row60] using out59
  obtain ⟨H,Hcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+61) []).take 5=
    (step 60 ((rows.getD (base+60) []).take 6) H.val).take 5 at out60
  have q61 : (rows.getD (base+61) []).take 5=row61 k.val E F G H := by
    simpa only [q60,row61] using out60
  have rec61 := actual_cut width rows hc (base+61) (by omega)
    4 hw5 _ q61 A61 high.acut
  exact ⟨F,G,H,A61,{
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    Fcut := Fcut
    Gcut := Gcut
    Hcut := Hcut
    Acut := high.acut
    cut61_four := cut61zero
    gate := rec61.symm.trans cut61zero
    high := ⟨w,z,B62,C63,D64,K65,high,w14⟩ }⟩

structure FiveProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19) (a b c A B C D E : Fin 2),
    Terminal56SixSixteenSixteenSeventh.ActualProfile
      width rows base j x y u t p s k a b c A B C D E ∧
      p.val=5 ∧ C.val=1 ∧ s.val=11 ∧ k.val=9 ∧ E.val=1
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,5]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,11]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,9]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,0]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,10]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,1]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,8]
  cut55_seven : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1
  cut59_six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1

theorem caps_phase56_six_sixteen_sixteen_five_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hFive : (rows.getD (base+55) []).getD 6 0=5) :
    FiveProfile width rows base := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩ :=
    Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile
      width rows hc base hb h56 h16 hSixteen
  have inc := history.columns.boundary.incoming
  have p5 : p.val=5 := inc.pval.trans hFive
  obtain ⟨C1,s11,k9⟩ := source_five p.val C.val s.val D.val k.val
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt) p5
    inc.incoming_image history.columns.source_band inc.formula57
  have E1 : E.val=1 := history.columns.future.2.2.1 k9
  have e1 : E=(1 : Fin 2) := Fin.ext E1
  obtain ⟨F,G,H,A61,forward⟩ := forward_history
    width rows hc base hb j x y u t p s k a b c A B C D E history
  have literal := nine_rows F G H
  have model58 : (rows.getD (base+58) []).take 6=row58 9 1 := by
    simpa only [k9,e1] using forward.q58
  have model59 : (rows.getD (base+59) []).take 6=row59 9 1 F := by
    simpa only [k9,e1] using forward.q59
  have model60 : (rows.getD (base+60) []).take 6=row60 9 1 F G := by
    simpa only [k9,e1] using forward.q60
  have model61 : (rows.getD (base+61) []).take 5=row61 9 1 F G H := by
    simpa only [k9,e1] using forward.q61
  have q61 := model61.trans literal.2.2.2
  have G1 : G.val=1 := by
    have bounds := G.isLt
    have choice : G.val=0 ∨ G.val=1 := by omega
    rcases choice with G0 | G1
    · have seven : (rows.getD (base+61) []).take 5=[7,6,8,14,7] := by
        simpa only [G0] using q61
      exact False.elim (Terminal61FourteenSixSeven.caps_phase61_fourteen_seven_excluded
        width rows hc base hb seven)
    · exact G1
  exact {
    prior := ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history,p5,C1,s11,k9,E1⟩
    q55 := by simpa only [p5] using inc.q55
    q56 := by simpa only [s11] using inc.q56
    q57 := by simpa only [k9] using inc.q57
    q58 := model58.trans literal.1
    q59 := model59.trans literal.2.1
    q60 := by simpa only [G1] using model60.trans literal.2.2.1
    q61 := by simpa only [G1] using q61
    cut55_seven := inc.Ccut.symm.trans C1
    cut57_six := inc.Ecut.symm.trans E1
    cut59_six := forward.Gcut.symm.trans G1 }

structure SixProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19) (a b c A B C D E : Fin 2),
    Terminal56SixSixteenSixteenSeventh.ActualProfile
      width rows base j x y u t p s k a b c A B C D E ∧
      p.val=6 ∧ C.val=1 ∧ s.val=13 ∧ k.val=11 ∧ E.val=1
  later : ∃ a b c d : Fin 2,
    Terminal61FourteenSixSeven.ActualProfile width rows base 6 a b c d
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,6]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,13]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,11]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,4]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,14]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,9]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,10]
  cut55_seven : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1
  cut59_six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0

theorem caps_phase56_six_sixteen_sixteen_six_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSix : (rows.getD (base+55) []).getD 6 0=6) :
    SixProfile width rows base := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩ :=
    Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile
      width rows hc base hb h56 h16 hSixteen
  have inc := history.columns.boundary.incoming
  have p6 : p.val=6 := inc.pval.trans hSix
  obtain ⟨sValue,kValue⟩ := source_six p.val C.val s.val D.val k.val
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    p6 inc.incoming_image inc.formula57
  obtain ⟨F,G,H,A61,forward⟩ := forward_history
    width rows hc base hb j x y u t p s k a b c A B C D E history
  have C1 : C.val=1 := by
    have bounds := C.isLt
    have choice : C.val=0 ∨ C.val=1 := by omega
    rcases choice with C0 | C1
    · have k10 : k.val=10 := by omega
      have gate : ((row61 10 E F G H).getD 4 0+A61.val)/10=0 := by
        simpa only [k10] using forward.gate
      have nine := (ten_gate E F G H A61 gate).2.2.2
      have model61 : (rows.getD (base+61) []).take 5=row61 10 E F G H := by
        simpa only [k10] using forward.q61
      have q61 := model61.trans nine
      obtain ⟨w,z,b62,c63,d64,k65,high,w14⟩ := forward.high
      have z9 : z.val=9 := high.xval.trans (take_value _ _ 5 4 (by decide) q61)
      exact False.elim
        (Terminal56SixSixteenSixteenTwoFuture.profile_fourteen_nine_excluded
          width rows hc base hb w z A61 b62 c63 d64 k65 high w14 z9)
    · exact C1
  have s13 : s.val=13 := by omega
  have k11 : k.val=11 := by omega
  have gate : ((row61 11 E F G H).getD 4 0+A61.val)/10=0 := by
    simpa only [k11] using forward.gate
  obtain ⟨E1,G1,q58,q59,q60,q61⟩ := eleven_gate E F G H A61 gate
  have model58 : (rows.getD (base+58) []).take 6=row58 11 E := by
    simpa only [k11] using forward.q58
  have model59 : (rows.getD (base+59) []).take 6=row59 11 E F := by
    simpa only [k11] using forward.q59
  have model60 : (rows.getD (base+60) []).take 6=row60 11 E F G := by
    simpa only [k11] using forward.q60
  have model61 : (rows.getD (base+61) []).take 5=row61 11 E F G H := by
    simpa only [k11] using forward.q61
  have entry := model61.trans q61
  let z : Fin 19 := ⟨6+H.val,by have bound := H.isLt; omega⟩
  have hx : z.val=6 ∨ z.val=7 := by
    change 6+H.val=6 ∨ 6+H.val=7
    have bound := H.isLt
    omega
  obtain ⟨a61,b62,c63,d64,later⟩ :=
    Terminal61FourteenSixSeven.caps_phase61_fourteen_six_seven_profile
      width rows hc base hb z hx entry
  have H0 : H.val=0 := by
    have selected : 6+H.val=6 := later.xsix
    omega
  have ez : z=(6 : Fin 19) := Fin.ext later.xsix
  exact {
    prior := ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history,p6,C1,s13,k11,E1⟩
    later := ⟨a61,b62,c63,d64,by simpa only [ez] using later⟩
    q55 := by simpa only [p6] using inc.q55
    q56 := by simpa only [s13] using inc.q56
    q57 := by simpa only [k11] using inc.q57
    q58 := model58.trans q58
    q59 := model59.trans q59
    q60 := model60.trans q60
    q61 := by simpa only [H0] using entry
    q65 := later.q65
    cut55_seven := inc.Ccut.symm.trans C1
    cut57_six := inc.Ecut.symm.trans E1
    cut59_six := forward.Gcut.symm.trans G1
    cut60_six := forward.Hcut.symm.trans H0 }

#print axioms caps_phase56_six_sixteen_sixteen_five_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_six_future_profile
end W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFuture
