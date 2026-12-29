import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenThreeFutureAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightSixtyFiveActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenSevenFuture
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenFutureHistory" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureActual
    `W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFuture.forward_history)
elab "p196SevenFutureValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
elab "p196SevenFutureCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev forward_history := p196SevenFutureHistory
private abbrev take_value := p196SevenFutureValue
private abbrev actual_cut := p196SevenFutureCut

theorem source_seven (p c s d k : Nat) (hc : c≤1) (hd : d≤1)
    (hp : p=7) (image55 : s=2*p+c)
    (image56 : k=(s+1)%10+(16+(s+d)/10)%10) :
    s=14+c ∧ k=12+c := by
  have hs : s=14+c := by omega
  have hmod : (s+1)%10=5+c := by omega
  have hdiv : (s+d)/10=1 := by omega
  rw [hmod,hdiv] at image56
  change k=5+c+7 at image56
  exact ⟨hs,by omega⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x y u t p s k : Fin 19)
    (a b c A B C D E F G H J61 : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenSeventh.ActualProfile
    width rows base j x y u t p s k a b c A B C D E
  forward : Terminal56SixSixteenSixteenFiveSixFuture.ForwardProfile
    width rows base k.val E F G H J61
  source_seven : p.val=7
  cut55_seven : C.val=0
  seventh56 : s.val=14
  sixth57 : k.val=12
  Ezero : E.val=0
  Gzero : G.val=0
  width_eight : 8≤width
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,7]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,16,16,14]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,14,12]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,5]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,15]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,10]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,8]
  cut60_five : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=1
  later : ∃ (w z : Fin 19) (b62 c63 d64 k65 : Fin 2)
      (v : Fin 19) (K64 : Fin 2),
    Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w z J61 b62 c63 d64 k65 v K64

theorem caps_phase56_six_sixteen_sixteen_seven_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) :
    ∃ (j : Fin 3) (x y u t p s k : Fin 19)
      (a b c A B C D E F G H J61 : Fin 2),
      ActualProfile width rows base j x y u t p s k a b c A B C D E F G H J61 := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,history⟩ :=
    Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile
      width rows hc base hb h56 h16 hSixteen
  have inc := history.columns.boundary.incoming
  have p7 : p.val=7 := inc.pval.trans hSeven
  obtain ⟨sValue,kValue⟩ := source_seven p.val C.val s.val D.val k.val
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    p7 inc.incoming_image inc.formula57
  obtain ⟨F,G,H,J61,forward⟩ := forward_history
    width rows hc base hb j x y u t p s k a b c A B C D E history
  have C0 : C.val=0 := by
    have bound := C.isLt
    have choice : C.val=0 ∨ C.val=1 := by omega
    rcases choice with zero | one
    · exact zero
    · have k13 : k.val=13 := by omega
      have gate := forward.gate
      rw [k13] at gate
      change ((Terminal56SixSixteenSixteenThreeFuture.low61 E F G H).getD 4 0+
        J61.val)/10=0 at gate
      exact False.elim
        (Terminal56SixSixteenSixteenThreeFuture.low_cut_impossible E F G H J61 gate)
  have s14 : s.val=14 := by omega
  have k12 : k.val=12 := by omega
  have image58 : (rows.getD (base+58) []).take 6=
      Terminal56SixSixteenSixteenTwoFuture.future58 E := by
    have image := forward.q58
    rw [k12] at image
    exact image
  have image59 : (rows.getD (base+59) []).take 6=
      Terminal56SixSixteenSixteenTwoFuture.future59 E F := by
    have image := forward.q59
    rw [k12] at image
    exact image
  have image60 : (rows.getD (base+60) []).take 6=
      Terminal56SixSixteenSixteenTwoFuture.future60 E F G := by
    have image := forward.q60
    rw [k12] at image
    exact image
  have image61 : (rows.getD (base+61) []).take 5=
      Terminal56SixSixteenSixteenTwoFuture.future61 E F G H := by
    have image := forward.q61
    rw [k12] at image
    exact image
  have literal := Terminal56SixSixteenSixteenTwoFuture.twelve_rows E F G H
  obtain ⟨w,z,b62,c63,d64,k65,high,w14⟩ := forward.high
  have value61 : (rows.getD (base+61) []).getD 4 0=8+2*E.val+G.val :=
    take_value _ _ 5 4 (by decide) (image61.trans literal.2.2.2)
  have zvalue : z.val=8+2*E.val+G.val := high.xval.trans value61
  have quotient : (8+2*E.val+G.val+J61.val)/10=0 := by
    simpa only [zvalue] using high.cut61four.symm.trans forward.cut61_four
  have E0 := Terminal56SixSixteenSixteenTwoFuture.twelve_first_zero
    E.val G.val J61.val quotient
  have G0 : G.val=0 := by
    have bound := G.isLt
    have choice : G.val=0 ∨ G.val=1 := by omega
    rcases choice with zero | one
    · exact zero
    · have z9 : z.val=9 := by simpa only [E0,one] using zvalue
      exact False.elim
        (Terminal56SixSixteenSixteenTwoFuture.profile_fourteen_nine_excluded
          width rows hc base hb w z J61 b62 c63 d64 k65 high w14 z9)
  have z8 : z.val=8 := by simpa only [E0,G0] using zvalue
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,9,5] := by
    simpa only [E0] using image58.trans literal.1
  have q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,7,15] := by
    simpa only [E0] using image59.trans literal.2.1
  have q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,10] := by
    simpa only [E0,G0] using image60.trans literal.2.2.1
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,14,8] := by
    simpa only [E0,G0] using image61.trans literal.2.2.2
  have hw8 := history.columns.boundary.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have rec60 := actual_cut width rows hc (base+60) (by omega)
    5 hw6 _ image60 H forward.Hcut
  have quotient60 :
      ((Terminal56SixSixteenSixteenTwoFuture.future60 E F G).getD 5 0+H.val)/10=1 := by
    rw [literal.2.2.1]
    exact Terminal56SixSixteenSixteenTwoFuture.sixty_cut_one E G H
  obtain ⟨v,K64,later⟩ := Terminal61FourteenEightSixtyFive.profile_fourteen_eight
    width rows hc base hb w z J61 b62 c63 d64 k65 high w14 z8
  exact ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,J61,{
    prior := history,
    forward := forward,
    source_seven := p7,
    cut55_seven := C0,
    seventh56 := s14,
    sixth57 := k12,
    Ezero := E0,
    Gzero := G0,
    width_eight := hw8,
    q55 := by simpa only [p7] using inc.q55,
    q56 := by simpa only [s14] using inc.q56,
    q57 := by simpa only [k12] using inc.q57,
    q58 := q58,
    q59 := q59,
    q60 := q60,
    q61 := q61,
    cut60_five := rec60.trans quotient60,
    later := ⟨w,z,b62,c63,d64,k65,v,K64,later⟩ }⟩

theorem caps_phase56_six_sixteen_sixteen_seven_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0 ∧
      (rows.getD (base+61) []).take 5=[7,6,8,14,8] ∧
      (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1 ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
  obtain ⟨j,x,y,u,t,p,s,k,a,b,c,A,B,C,D,E,F,G,H,J61,profile⟩ :=
    caps_phase56_six_sixteen_sixteen_seven_future_profile
      width rows hc base hb h56 h16 hSixteen hSeven
  obtain ⟨w,z,b62,c63,d64,k65,v,K64,later⟩ := profile.later
  exact ⟨profile.prior.columns.boundary.incoming.Ccut.symm.trans profile.cut55_seven,
    profile.prior.columns.boundary.incoming.Ecut.symm.trans profile.Ezero,
    profile.forward.Gcut.symm.trans profile.Gzero,profile.q61,later.q65four,
    later.prior.acut.symm.trans later.a_zero,
    later.prior.ccut.symm.trans later.c_one,
    later.prior.kcut.symm.trans later.k_zero⟩

#print axioms source_seven
#print axioms caps_phase56_six_sixteen_sixteen_seven_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_seven_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenSevenFuture
