import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSevenEighthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenSevenFutureActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenEighthEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
elab "p196SevenEighthForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196SevenEighthValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_value)
elab "p196SevenEighthCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
elab "p196SevenEighthExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61FourteenEightSixtyFiveActual
    `W20ScalarT240.Terminal61FourteenEightSixtyFive.take_succ_getD)
elab "p196SevenEighthBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual
    `W20ScalarT240.Terminal56SixSixteenSixteenSeventh.getD_bound)
elab "p196SevenEighthShifted" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.shifted_cell)
private abbrev actual_edge := p196SevenEighthEdge
private abbrev actual_forward := p196SevenEighthForward
private abbrev take_value := p196SevenEighthValue
private abbrev actual_cut := p196SevenEighthCut
private abbrev take_succ_getD := p196SevenEighthExtend
private abbrev getD_bound := p196SevenEighthBound
private abbrev shifted_cell := p196SevenEighthShifted

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hn : n<width)
    (prefix : List Nat) (hp : (rows.getD t []).take n=prefix) :
    ∃ z : Fin 19, z.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=prefix ++ [z.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let z : Fin 19 := ⟨(rows.getD t []).getD n 0,
    Nat.lt_succ_of_le (getD_bound _ n ports.2.2.1)⟩
  have index : n<(rows.getD t []).length := by
    rw [ports.1]
    exact hn
  refine ⟨z,rfl,?_⟩
  calc
    (rows.getD t []).take (n+1)=(rows.getD t []).take n ++ [z.val] :=
      take_succ_getD _ n index
    _=prefix ++ [z.val] := congrArg (fun q : List Nat => q ++ [z.val]) hp

theorem actual55_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (t B : Nat) (hB : B≤1) (ht : t=4 ∨ t=13)
    (tval : t=(rows.getD (base+54) []).getD 6 0)
    (Bcut : B=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7) :
    3≤(rows.getD (base+55) []).getD 7 0 := by
  have phase : base+54<240 := by omega
  have next : (base+54+1)%240=base+55 := by omega
  have he := actual_edge width rows hc (base+54) phase
  rw [next] at he
  have ports := edge_ports width (base+54) _ _ he
  have index : 6<(rows.getD (base+54) []).length := by
    rw [ports.1]
    omega
  have digit : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=
      (t+B)%10 := by
    rw [highDigitAt_eq _ _ 6 index,←tval,←Bcut]
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have image := shifted_cell width (base+54) _ _ he clock54 advance54
    7 (by decide) (by omega)
  change (rows.getD (base+55) []).getD 7 0=
    lowDigitAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 7+
      highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6 at image
  rw [digit] at image
  have lower := high_digit_lower t B hB ht
  omega

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (r w k u v z R : Fin 19) (a b A B C D d f h : Fin 2) : Prop where
  width_eight : 8≤width
  rval : r.val=(rows.getD (base+55) []).getD 7 0
  wval : w.val=(rows.getD (base+56) []).getD 7 0
  kval : k.val=(rows.getD (base+57) []).getD 6 0
  uval : u.val=(rows.getD (base+58) []).getD 6 0
  vval : v.val=(rows.getD (base+59) []).getD 6 0
  zval : z.val=(rows.getD (base+60) []).getD 6 0
  Rval : R.val=(rows.getD (base+61) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  Acut : A.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7
  Bcut : B.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  fcut : f.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  hcut : h.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,8,7,r.val]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,16,14,w.val]
  q57 : (rows.getD (base+57) []).take 7=[8,9,7,8,14,12,k.val]
  q58 : (rows.getD (base+58) []).take 7=[16,18,14,17,9,5,u.val]
  q59 : (rows.getD (base+59) []).take 7=[15,16,14,13,7,15,v.val]
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,z.val]
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,8,R.val]
  image55 : (rows.getD (base+56) []).take 8=
    (step 55 [7,6,3,5,8,8,7,r.val] a.val).take 8
  image56 : (rows.getD (base+57) []).take 7=
    (step 56 [14,12,6,10,16,16,14,w.val] b.val).take 7
  image57 : (rows.getD (base+58) []).take 7=
    (step 57 [8,9,7,8,14,12,k.val] A.val).take 7
  image58 : (rows.getD (base+59) []).take 7=
    (step 58 [16,18,14,17,9,5,u.val] B.val).take 7
  image59 : (rows.getD (base+60) []).take 7=
    (step 59 [15,16,14,13,7,15,v.val] C.val).take 7
  image60 : (rows.getD (base+61) []).take 6=
    (step 60 [11,14,10,7,16,10,z.val] D.val).take 6
  source_lower : 3≤r.val
  gate55 : (r.val+a.val)/10=0
  link56 : d.val=(w.val+b.val)/10
  gate57 : (k.val+A.val)/10=0
  link58 : f.val=(u.val+B.val)/10
  gate59 : (v.val+C.val)/10=0
  link60 : h.val=(z.val+D.val)/10
  lower61 : 1≤R.val
  upper61 : R.val≤8
  selected : Port r.val a.val w.val b.val d.val k.val A.val u.val f.val
    v.val C.val z.val D.val h.val R.val

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x y u t p s k : Fin 19)
      (a b c A B C D E F G H J61 : Fin 2),
    Terminal56SixSixteenSixteenSevenFuture.ActualProfile
      width rows base j x y u t p s k a b c A B C D E F G H J61
  late : ∃ (w x : Fin 19) (a b c d k : Fin 2)
      (u r s t : Fin 19) (D A B C : Fin 2),
    Terminal56SixSixteenSixteenTwoSixth.SixthProfile
      width rows base w x a b c d k u r s t D A B C
  incoming : ∃ (r w k u v z R : Fin 19) (a b A B C D d f h : Fin 2),
    IncomingProfile width rows base r w k u v z R a b A B C D d f h

theorem caps_phase56_six_sixteen_sixteen_seven_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) :
    OriginalProfile width rows base := by
  obtain ⟨j,x,y,u,t,p,s,k,a0,b0,c0,A0,B0,C0,D0,E0,F0,G0,H0,J61,history⟩ :=
    Terminal56SixSixteenSixteenSevenFuture.caps_phase56_six_sixteen_sixteen_seven_future_profile
      width rows hc base hb h56 h16 hSixteen hSeven
  have inc := history.prior.columns.boundary.incoming
  obtain ⟨w61,x61,b62,c63,d64,k65,u64,K64,later⟩ := history.later
  obtain ⟨R61,S62,T63,L61,L62,L63,late⟩ :=
    Terminal56SixSixteenSixteenTwoSixth.profile_sixth61_bounds
      width rows hc base hb w61 x61 J61 b62 c63 d64 k65 u64 K64 later
  have hw8 := history.width_eight
  have hw7 : 7≤width := by omega
  have hw6 : 6≤width := by omega
  have table :
      ((j.val=0 ∨ j.val=2) ∧
        ((x.val=11 ∧ Terminal56SixSixteenSixteenSeventh.OuterEleven
          y.val A0.val b0.val t.val p.val C0.val) ∨
         (x.val=16 ∧ Terminal56SixSixteenSixteenSeventh.OuterSixteen
          y.val A0.val b0.val t.val p.val C0.val))) ∨
      (j.val=1 ∧ x.val=6 ∧ Terminal56SixSixteenSixteenSeventh.Middle
        y.val A0.val b0.val t.val p.val C0.val) := by
    rcases history.prior.selected with outer | middle
    · exact Or.inl outer
    · exact Or.inr ⟨middle.1,middle.2.1,middle.2.2.1⟩
  have tChoice := seventh54_values j.val x.val y.val A0.val b0.val t.val p.val C0.val
    (Nat.le_of_lt_succ b0.isLt) history.source_seven table
  have sourceLower := actual55_lower width rows hc base hb hw8 t.val B0.val
    (Nat.le_of_lt_succ B0.isLt) tChoice
    history.prior.columns.tval history.prior.columns.Bcut
  obtain ⟨r55,rval,q55⟩ := actual_extend width rows hc
    (base+55) (by omega) 7 (by omega) _ history.q55
  obtain ⟨w56,wval,q56⟩ := actual_extend width rows hc
    (base+56) (by omega) 7 (by omega) _ history.q56
  obtain ⟨k57,kval,q57⟩ := actual_extend width rows hc
    (base+57) (by omega) 6 (by omega) _ history.q57
  obtain ⟨u58,uval,q58⟩ := actual_extend width rows hc
    (base+58) (by omega) 6 (by omega) _ history.q58
  obtain ⟨v59,vval,q59⟩ := actual_extend width rows hc
    (base+59) (by omega) 6 (by omega) _ history.q59
  obtain ⟨z60,zval,q60⟩ := actual_extend width rows hc
    (base+60) (by omega) 6 (by omega) _ history.q60
  obtain ⟨a55,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨b56,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  obtain ⟨A57,Acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨B58,Bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨C59,Ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨D60,Dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have image55 : (rows.getD (base+56) []).take 8=
      (step 55 [7,6,3,5,8,8,7,r55.val] a55.val).take 8 := by
    simpa only [forwardPrefix,q55] using out55
  have image56 : (rows.getD (base+57) []).take 7=
      (step 56 [14,12,6,10,16,16,14,w56.val] b56.val).take 7 := by
    simpa only [forwardPrefix,q56] using out56
  have image57 : (rows.getD (base+58) []).take 7=
      (step 57 [8,9,7,8,14,12,k57.val] A57.val).take 7 := by
    simpa only [forwardPrefix,q57] using out57
  have image58 : (rows.getD (base+59) []).take 7=
      (step 58 [16,18,14,17,9,5,u58.val] B58.val).take 7 := by
    simpa only [forwardPrefix,q58] using out58
  have image59 : (rows.getD (base+60) []).take 7=
      (step 59 [15,16,14,13,7,15,v59.val] C59.val).take 7 := by
    simpa only [forwardPrefix,q59] using out59
  have image60 : (rows.getD (base+61) []).take 6=
      (step 60 [11,14,10,7,16,10,z60.val] D60.val).take 6 := by
    simpa only [forwardPrefix,q60] using out60
  have rec55 := actual_cut width rows hc (base+55) (by omega) 7 hw8 _ q55 a55 acut
  have rec56 := actual_cut width rows hc (base+56) (by omega) 7 hw8 _ q56 b56 bcut
  have rec57 := actual_cut width rows hc (base+57) (by omega) 6 hw7 _ q57 A57 Acut
  have rec58 := actual_cut width rows hc (base+58) (by omega) 6 hw7 _ q58 B58 Bcut
  have rec59 := actual_cut width rows hc (base+59) (by omega) 6 hw7 _ q59 C59 Ccut
  have rec60 := actual_cut width rows hc (base+60) (by omega) 6 hw7 _ q60 D60 Dcut
  have gate55 : (r55.val+a55.val)/10=0 :=
    rec55.symm.trans (inc.Ccut.symm.trans history.cut55_seven)
  have link56 : D0.val=(w56.val+b56.val)/10 := inc.Dcut.trans rec56
  have gate57 : (k57.val+A57.val)/10=0 :=
    rec57.symm.trans (inc.Ecut.symm.trans history.Ezero)
  have link58 : F0.val=(u58.val+B58.val)/10 := history.forward.Fcut.trans rec58
  have gate59 : (v59.val+C59.val)/10=0 :=
    rec59.symm.trans (history.forward.Gcut.symm.trans history.Gzero)
  have link60 : H0.val=(z60.val+D60.val)/10 := history.forward.Hcut.trans rec60
  have scalar55 : w56.val=r55.val%10+(r55.val+a55.val)%10 :=
    wval.trans ((take_value _ _ 8 7 (by decide) image55).trans
      (coordinate55 r55.val a55.val))
  have scalar56 : k57.val=(w56.val+1)%10+(14+D0.val)%10 := by
    have image := kval.trans ((take_value _ _ 7 6 (by decide) image56).trans
      (coordinate56 w56.val b56.val))
    rw [←link56] at image
    exact image
  have scalar57 : u58.val=(k57.val+1)%10+(k57.val+A57.val)%10 :=
    uval.trans ((take_value _ _ 7 6 (by decide) image57).trans
      (coordinate57 k57.val A57.val))
  have scalar58 : v59.val=u58.val%10+(5+F0.val)%10 := by
    have image := vval.trans ((take_value _ _ 7 6 (by decide) image58).trans
      (coordinate58 u58.val B58.val))
    rw [←link58] at image
    exact image
  have scalar59 : z60.val=(v59.val+1)%10+(v59.val+C59.val)%10 :=
    zval.trans ((take_value _ _ 7 6 (by decide) image59).trans
      (coordinate59 v59.val C59.val))
  have scalar60 : R61.val=(z60.val+1)%10+(10+H0.val)%10 := by
    have image := late.rval.trans ((take_value _ _ 6 5 (by decide) image60).trans
      (coordinate60 z60.val D60.val))
    rw [←link60] at image
    exact image
  have lower55 : 3≤r55.val := by simpa only [rval] using sourceLower
  have selected := eighth_ports r55.val w56.val k57.val u58.val v59.val z60.val R61.val
    a55 b56 A57 B58 C59 D60 D0 F0 H0 lower55
    (Nat.le_of_lt_succ r55.isLt)
    gate55 scalar55 link56 scalar56 gate57 scalar57 link58 scalar58
    gate59 scalar59 link60 scalar60 late.lower61 late.upper61
  exact {
    prior := ⟨j,x,y,u,t,p,s,k,a0,b0,c0,A0,B0,C0,D0,E0,F0,G0,H0,J61,history⟩,
    late := ⟨w61,x61,J61,b62,c63,d64,k65,u64,R61,S62,T63,K64,L61,L62,L63,late⟩,
    incoming := ⟨r55,w56,k57,u58,v59,z60,R61,a55,b56,A57,B58,C59,D60,D0,F0,H0,{
      width_eight := hw8,
      rval := rval,
      wval := wval,
      kval := kval,
      uval := uval,
      vval := vval,
      zval := zval,
      Rval := late.rval,
      acut := acut,
      bcut := bcut,
      Acut := Acut,
      Bcut := Bcut,
      Ccut := Ccut,
      Dcut := Dcut,
      dcut := inc.Dcut,
      fcut := history.forward.Fcut,
      hcut := history.forward.Hcut,
      q55 := q55,
      q56 := q56,
      q57 := q57,
      q58 := q58,
      q59 := q59,
      q60 := q60,
      q61 := late.q61,
      image55 := image55,
      image56 := image56,
      image57 := image57,
      image58 := image58,
      image59 := image59,
      image60 := image60,
      source_lower := lower55,
      gate55 := gate55,
      link56 := link56,
      gate57 := gate57,
      link58 := link58,
      gate59 := gate59,
      link60 := link60,
      lower61 := late.lower61,
      upper61 := late.upper61,
      selected := selected }⟩ }

theorem caps_phase56_six_sixteen_sixteen_seven_eighth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) :
    ((rows.getD (base+55) []).getD 7 0=4 ∨ (rows.getD (base+55) []).getD 7 0=5) ∧
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=1 ∧
      highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1 ∧
      ((rows.getD (base+61) []).getD 5 0=1 ∨
       (rows.getD (base+61) []).getD 5 0=5 ∨
       (rows.getD (base+61) []).getD 5 0=6 ∨
       (rows.getD (base+61) []).getD 5 0=7 ∨
       (rows.getD (base+61) []).getD 5 0=8) := by
  have history := caps_phase56_six_sixteen_sixteen_seven_eighth_profile
    width rows hc base hb h56 h16 hSixteen hSeven
  obtain ⟨r,w,k,u,v,z,R,a,b,A,B,C,D,d,f,h,p⟩ := history.incoming
  have values := port_values r.val a.val w.val b.val d.val k.val A.val u.val f.val
    v.val C.val z.val D.val h.val R.val (Nat.le_of_lt_succ C.isLt) p.selected
  simpa only [p.rval,p.fcut,p.hcut,p.Rval] using values

#print axioms actual55_lower
#print axioms caps_phase56_six_sixteen_sixteen_seven_eighth_profile
#print axioms caps_phase56_six_sixteen_sixteen_seven_eighth_values
end W20ScalarT240.Terminal56SixSixteenSixteenSevenEighth
