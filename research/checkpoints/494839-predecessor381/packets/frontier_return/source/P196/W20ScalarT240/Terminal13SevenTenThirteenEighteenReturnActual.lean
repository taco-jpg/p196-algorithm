import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenReturnAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenActual
import P196.W20ScalarT240.Terminal25OtherFourthActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenReturn
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem phase_late (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤29) : base+t<240 := by omega

structure EarlyProfile (rows : List (List Nat)) (base : Nat) (f g h : Fin 2) : Prop where
  q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9]
  cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0
  fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8
  gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8
  hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8
  q18 : (rows.getD (base+18) []).take 8=row18
  q19 : (rows.getD (base+19) []).take 8=row19 f.val
  q20 : (rows.getD (base+20) []).take 8=row20 f.val g.val
  q21 : (rows.getD (base+21) []).take 7=row21 f.val g.val h.val
  trace : EarlyRows f.val g.val h.val

private theorem early_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0) :
    ∃ f g h : Fin 2, EarlyProfile rows base f g h := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 8 (by decide) hw 8 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8 := aa
  have azero : a.val=0 := acut.trans cut17
  have q18 : (rows.getD (base+18) []).take 8=row18 := by
    change (rows.getD (base+18) []).take 8=
      (step 17 ((rows.getD (base+17) []).take 8) a.val).take 8 at e17
    simpa only [q17,azero,row18] using e17
  obtain ⟨f,fa,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 8 (by decide) hw 8 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8 := fa
  have q19 : (rows.getD (base+19) []).take 8=row19 f.val := by
    change (rows.getD (base+19) []).take 8=
      (step 18 ((rows.getD (base+18) []).take 8) f.val).take 8 at e18
    simpa only [q18,row19] using e18
  obtain ⟨g,ga,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 8 (by decide) hw 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8 := ga
  have q20 : (rows.getD (base+20) []).take 8=row20 f.val g.val := by
    change (rows.getD (base+20) []).take 8=
      (step 19 ((rows.getD (base+19) []).take 8) g.val).take 8 at e19
    simpa only [q19,row20] using e19
  obtain ⟨h,ha,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 8 (by decide) hw 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8 := ha
  have q21 : (rows.getD (base+21) []).take 7=row21 f.val g.val h.val := by
    change (rows.getD (base+21) []).take 7=
      (step 20 ((rows.getD (base+20) []).take 8) h.val).take 7 at e20
    simpa only [q20,row21] using e20
  exact ⟨f,g,h,q17,cut17,fcut,gcut,hcut,q18,q19,q20,q21,early_certificate f g h⟩

structure MiddleProfile (rows : List (List Nat)) (base : Nat)
    (f g i j k l : Fin 2) : Prop where
  q21 : (rows.getD (base+21) []).take 7=source21 f.val g.val
  icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7
  kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7
  lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  q22 : (rows.getD (base+22) []).take 7=middle22 f.val g.val i.val
  q23 : (rows.getD (base+23) []).take 7=middle23 f.val g.val i.val j.val
  q24 : (rows.getD (base+24) []).take 7=middle24 f.val g.val i.val j.val k.val
  q25 : (rows.getD (base+25) []).take 6=middle25 f.val g.val i.val j.val k.val l.val
  trace : MiddleRows f.val g.val i.val j.val k.val l.val
  cut23_six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=
    Terminal13SevenTenThirteenEighteenReturn.q23 f.val g.val i.val k.val
  qbound : Terminal13SevenTenThirteenEighteenReturn.q23 f.val g.val i.val k.val≤1

private theorem middle_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (f g : Fin 2)
    (q21 : (rows.getD (base+21) []).take 7=source21 f.val g.val) :
    ∃ i j k l : Fin 2, MiddleProfile rows base f g i j k l := by
  obtain ⟨i,ia,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 7 (by decide) hw 7 (by decide)
  have icut : i.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7 := ia
  have q22 : (rows.getD (base+22) []).take 7=middle22 f.val g.val i.val := by
    change (rows.getD (base+22) []).take 7=
      (step 21 ((rows.getD (base+21) []).take 7) i.val).take 7 at e21
    simpa only [q21,middle22] using e21
  obtain ⟨j,ja,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 7 (by decide) hw 7 (by decide)
  have jcut : j.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7 := ja
  have q23 : (rows.getD (base+23) []).take 7=middle23 f.val g.val i.val j.val := by
    change (rows.getD (base+23) []).take 7=
      (step 22 ((rows.getD (base+22) []).take 7) j.val).take 7 at e22
    simpa only [q22,middle23] using e22
  obtain ⟨k,ka,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 7 (by decide) hw 7 (by decide)
  have kcut : k.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7 := ka
  have q24 : (rows.getD (base+24) []).take 7=middle24 f.val g.val i.val j.val k.val := by
    change (rows.getD (base+24) []).take 7=
      (step 23 ((rows.getD (base+23) []).take 7) k.val).take 7 at e23
    simpa only [q23,middle24] using e23
  obtain ⟨l,la,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 7 (by decide) hw 6 (by decide)
  have lcut : l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 := la
  have q25 : (rows.getD (base+25) []).take 6=middle25 f.val g.val i.val j.val k.val l.val := by
    change (rows.getD (base+25) []).take 6=
      (step 24 ((rows.getD (base+24) []).take 7) l.val).take 6 at e24
    simpa only [q24,middle25] using e24
  have checked := middle_certificate f g i j k l
  have q23lit := q23.trans checked.2.1
  have value23 : (rows.getD (base+23) []).getD 6 0=v23 f.val g.val i.val :=
    take_value _ _ 7 6 (by decide) q23lit
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=
      ((rows.getD (base+23) []).getD 6 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7)/10 :=
    highCarryAt_eq _ _ 6 (by rw [ports23.1]; omega)
  have cut23_six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=
      Terminal13SevenTenThirteenEighteenReturn.q23 f.val g.val i.val k.val := by
    rw [value23,←kcut] at rec23
    exact rec23
  have qbound : Terminal13SevenTenThirteenEighteenReturn.q23 f.val g.val i.val k.val≤1 := by
    rw [←cut23_six]
    exact ports23.2.2.2.2.1 6
  exact ⟨i,j,k,l,q21,icut,jcut,kcut,lcut,q22,q23,q24,q25,checked,cut23_six,qbound⟩

structure ExitProfile (rows : List (List Nat)) (base q : Nat)
    (a b c m : Fin 2) : Prop where
  prior25 : Terminal25OtherFourth.ActualProfile rows base 14
  q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,10+q]
  acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5
  bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5
  ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5
  mcut : m.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  q26 : (rows.getD (base+26) []).take 5=exit26 q a.val
  q27 : (rows.getD (base+27) []).take 5=exit27 q a.val b.val
  cut25_four : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1
  cut27_four : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=0
  gate27 : ((exit27 q a.val b.val).getD 4 0+c.val)/10=0
  selected : q=0 ∧ a.val=0 ∧ c.val=0
  q26_literal : (rows.getD (base+26) []).take 5=[17,5,10,8,1]
  q27_literal : (rows.getD (base+27) []).take 5=[14,13,6,9,9]
  q28_four : (rows.getD (base+28) []).take 4=[9,7,13,18]
  q29_three : (rows.getD (base+29) []).take 3=[17,11,13]
  cut29_two : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=1

private theorem exit_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q : Nat) (qb : q≤1)
    (q25 : (rows.getD (base+25) []).take 5=[8,12,14,13,10+q])
    (prior25 : Terminal25OtherFourth.ActualProfile rows base 14) :
    ∃ a b c m : Fin 2, ExitProfile rows base q a b c m := by
  obtain ⟨a,aa,e25⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5 := aa
  have q26 : (rows.getD (base+26) []).take 5=exit26 q a.val := by
    change (rows.getD (base+26) []).take 5=
      (step 25 ((rows.getD (base+25) []).take 5) a.val).take 5 at e25
    simpa only [q25,exit26] using e25
  obtain ⟨b,ba,e26⟩ := caps_forward_prefix width rows hc base hb
    26 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+26) []) (scalarCarry (base+26)) 5 := ba
  have q27 : (rows.getD (base+27) []).take 5=exit27 q a.val b.val := by
    change (rows.getD (base+27) []).take 5=
      (step 26 ((rows.getD (base+26) []).take 5) b.val).take 5 at e26
    simpa only [q26,exit27] using e26
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_late base 25 hb (by decide)))
  have ports27 := edge_ports width (base+27) _ _
    (actual_edge width rows hc (base+27) (phase_late base 27 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5,
    Nat.lt_succ_of_le (ports27.2.2.2.2.1 5)⟩
  let m : Fin 2 := ⟨highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6,
    Nat.lt_succ_of_le (ports25.2.2.2.2.1 6)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5 := rfl
  have mcut : m.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 := rfl
  have value25 : (rows.getD (base+25) []).getD 4 0=10+q :=
    take_value _ _ 5 4 (by decide) q25
  have value25four : (rows.getD (base+25) []).getD 3 0=13 :=
    take_value _ _ 5 3 (by decide) q25
  have rec25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=
      ((rows.getD (base+25) []).getD 4 0+
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports25.1]; omega)
  rw [value25,←acut] at rec25
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have cut25four : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1 := by
    omega
  have picked : Terminal25OtherFourth.Profile 14 13 1
      (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
      (highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4)
      (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
      ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
      ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3) := by
    simpa only [Terminal25OtherFourth.ActualProfile,value25four,cut25four] using prior25
  have chosen := profile_selected _ _ _ _ _ _ _ picked
  have value27 := take_value _ _ 5 4 (by decide) q27
  have rec27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=
      ((rows.getD (base+27) []).getD 4 0+
        highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports27.1]; omega)
  have gate27 : ((exit27 q a.val b.val).getD 4 0+c.val)/10=0 := by
    rw [value27,←ccut] at rec27
    exact rec27.symm.trans chosen.1
  have selected := exit_certificate q qb a b c gate27
  refine ⟨a,b,c,m,?_⟩
  exact { prior25 := prior25
          q25 := q25
          acut := acut
          bcut := bcut
          ccut := ccut
          mcut := mcut
          q26 := q26
          q27 := q27
          cut25_four := cut25four
          cut27_four := chosen.1
          gate27 := gate27
          selected := ⟨selected.1,selected.2.1,selected.2.2.1⟩
          q26_literal := q26.trans selected.2.2.2.1
          q27_literal := q27.trans selected.2.2.2.2
          q28_four := chosen.2.2.2.2.1
          q29_three := chosen.2.2.2.2.2
          cut29_two := chosen.2.1 }

private theorem phases_twentyfour (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+24)-1=base+23 ∧ (base+23+1)%240=base+24 ∧
    (base+24+1)%240=base+25 ∧ base+23<240 ∧ base+24<240 ∧
    clock ((base+24)-1)=0 ∧ advance ((base+24)-1)≠1 ∧
    clock (base+24)=1 ∧ advance (base+24)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_twentyfour (l : Nat) (hl : l≤1) :
    (norm [14,3,18,5,8,11,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

private theorem actual_twentyfour_dual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q24 : (rows.getD (base+24) []).take 7=[14,3,18,5,8,11,9])
    (cutB : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=0)
    (cutC : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=0) : False := by
  obtain ⟨prevPhase,next23,next24,lt23,lt24,clock23,advance23,clock24,advance24⟩ :=
    phases_twentyfour base hb
  have e23 := actual_edge width rows hc (base+23) lt23
  rw [next23] at e23
  have e23' : edgeB width ((base+24)-1)
      (rows.getD (base+23) []) (rows.getD (base+24) [])=true := by
    simpa only [prevPhase] using e23
  have e24 := actual_edge width rows hc (base+24) lt24
  rw [next24] at e24
  have ports24 := edge_ports width (base+24) _ _ e24
  have low : lowCarryAt (rows.getD (base+24) [])
      (leftLow (base+24) (cut (base+24))) 7=1 := by
    change (norm ((rows.getD (base+24) []).take 7)
      (leftLow (base+24) (cut (base+24)))).2=1
    rw [q24]
    exact low_twentyfour _ (leftLow_le_one _ _)
  have value24 : (rows.getD (base+24) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) q24
  have previous : highDigitAt (rows.getD (base+24) []) (scalarCarry (base+24)) (7-1)=9 := by
    have rec24 := highDigitAt_eq (rows.getD (base+24) []) (scalarCarry (base+24))
      6 (by rw [ports24.1]; omega)
    rw [value24,cutB] at rec24
    exact rec24
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+24)
    (rows.getD (base+23) []) (rows.getD (base+24) []) (rows.getD (base+25) [])
    e23' e24 clock23 advance23 clock24 advance24 7 (by decide) hw low cutB
    (by simpa only [next24] using cutC) previous

structure ReturnProfile (rows : List (List Nat)) (base : Nat)
    (f g h i j k l a b c m : Fin 2) : Prop where
  early : EarlyProfile rows base f g h
  middle : MiddleProfile rows base f g i j k l
  late : ExitProfile rows base (q23 f.val g.val i.val k.val) a b c m
  selected : f.val=0 ∧ g.val=0 ∧ i.val=1 ∧ k.val=0
  q21 : (rows.getD (base+21) []).take 7=[9,5,13,7,8,8,10]
  q22 : (rows.getD (base+22) []).take 7=[18,11,6,15,16,17,1]
  q23 : (rows.getD (base+23) []).take 7=[16,11,8,12,13,15,9]
  q24 : (rows.getD (base+24) []).take 7=[14,3,18,5,8,11,9]
  q25 : (rows.getD (base+25) []).take 6=[8,12,14,13,10,1+l.val]
  cut23_six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0
  cut25_five : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=0
  cut27_five : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0
  zero_route : l.val=0 → m.val=1

private theorem return_actual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q17 : (rows.getD (base+17) []).take 8=[10,7,6,8,11,13,18,9])
    (cut17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 8=0)
    (prior25 : Terminal25OtherFourth.ActualProfile rows base 14) :
    ∃ f g h i j k l a b c m : Fin 2, ReturnProfile rows base f g h i j k l a b c m := by
  obtain ⟨f,g,h,early⟩ := early_actual width rows hc base hb hw q17 cut17
  have q21 := early.q21.trans early.trace.2.2.2
  have hw7 : 7≤width := by omega
  obtain ⟨i,j,k,l,middle⟩ := middle_actual width rows hc base hb hw7 f g q21
  have q25six := middle.q25.trans middle.trace.2.2.2
  have q25five : (rows.getD (base+25) []).take 5=
      [8,12,14,13,10+q23 f.val g.val i.val k.val] := by
    have crop := congrArg (fun p : List Nat => p.take 5) q25six
    simpa only [List.take_take,Nat.min_self] using crop
  obtain ⟨a,b,c,m,late⟩ := exit_actual width rows hc base hb (Nat.le_trans (by decide) hw)
    (q23 f.val g.val i.val k.val) middle.qbound q25five prior25
  have zero25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=0 :=
    late.acut.symm.trans late.selected.2.1
  have ports25 := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (phase_late base 25 hb (by decide)))
  have value25 : (rows.getD (base+25) []).getD 5 0=t25 f.val g.val i.val k.val l.val :=
    take_value _ _ 6 5 (by decide) q25six
  have rec25 : highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=
      ((rows.getD (base+25) []).getD 5 0+
        highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6)/10 :=
    highCarryAt_eq _ _ 5 (by rw [ports25.1]; omega)
  have gate25 : (t25 f.val g.val i.val k.val l.val+m.val)/10=0 := by
    rw [value25,←late.mcut] at rec25
    exact rec25.symm.trans zero25
  have selected := middle_select f g i k l m late.selected.1 gate25
  have fzero := selected.1
  have gzero := selected.2.1
  have ione := selected.2.2.1
  have kzero := selected.2.2.2
  have q21lit : (rows.getD (base+21) []).take 7=[9,5,13,7,8,8,10] := by
    calc
      _ = source21 f.val g.val := q21
      _ = [9,5,13,7,8,8,10] := by rw [fzero,gzero]; rfl
  have fixed := selected_middle_rows j l
  have q22lit : (rows.getD (base+22) []).take 7=[18,11,6,15,16,17,1] := by
    have rows22 := middle.q22
    rw [fzero,gzero,ione] at rows22
    exact rows22.trans fixed.1
  have q23lit : (rows.getD (base+23) []).take 7=[16,11,8,12,13,15,9] := by
    have rows23 := middle.q23
    rw [fzero,gzero,ione] at rows23
    exact rows23.trans fixed.2.1
  have q24lit : (rows.getD (base+24) []).take 7=[14,3,18,5,8,11,9] := by
    have rows24 := middle.q24
    rw [fzero,gzero,ione,kzero] at rows24
    exact rows24.trans fixed.2.2.1
  have q25lit : (rows.getD (base+25) []).take 6=[8,12,14,13,10,1+l.val] := by
    have rows25 := middle.q25
    rw [fzero,gzero,ione,kzero] at rows25
    exact rows25.trans fixed.2.2.2
  have zero_route : l.val=0 → m.val=1 := by
    intro lzero
    have mb : m.val≤1 := Nat.le_of_lt_succ m.isLt
    have nonzero : m.val≠0 := by
      intro mzero
      exact actual_twentyfour_dual width rows hc base hb hw7 q24lit
        (middle.lcut.symm.trans lzero) (late.mcut.symm.trans mzero)
    omega
  refine ⟨f,g,h,i,j,k,l,a,b,c,m,?_⟩
  exact { early := early
          middle := middle
          late := late
          selected := selected
          q21 := q21lit
          q22 := q22lit
          q23 := q23lit
          q24 := q24lit
          q25 := q25lit
          cut23_six := middle.cut23_six.trans late.selected.1
          cut25_five := zero25
          cut27_five := late.ccut.symm.trans late.selected.2.2
          zero_route := zero_route }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : ∃ j i : Fin 2, ∃ p q r s t x y : Fin 19, ∃ b c d a l u a9 b9 c9 d9 e8 : Fin 2,
    Terminal13SevenTenThirteenEighteen.ActualProfile
      width rows base k11 j i p q r s t x y b c d a l u a9 b9 c9 d9 e8
  width_ten : 10≤width
  future : ∃ f g h i j k l a b c m : Fin 2, ReturnProfile rows base f g h i j k l a b c m

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ActualProfile width rows base k11 := by
  obtain ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,a9,b9,c9,d9,e8,prior⟩ :=
    Terminal13SevenTenThirteenEighteen.caps_low11_phase13_seven_ten_thirteen_eighteen_profile
      width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  have width_ten := prior.prior.prior.prior.width_ten
  obtain ⟨af,bf,cf,df,ef,zf,ff,gf,hf,ifin,future⟩ := prior.prior.prior.prior.prior
  obtain ⟨y0,a0,b0,c0,d0,e0,f0,g0,h0,t0,i0,j0,k0,l0,old,tail⟩ := future.prior
  obtain ⟨f,g,h,i7,j7,k7,l7,a5,b5,c5,m6,returned⟩ :=
    return_actual width rows hc base hb (Nat.le_trans (by decide) width_ten)
      prior.q17 prior.cut17_eight tail.tail.future25
  exact { prior := ⟨j,i,p,q,r,s,t,x,y,b,c,d,a,l,u,a9,b9,c9,d9,e8,prior⟩
          width_ten := width_ten
          future := ⟨f,g,h,i7,j7,k7,l7,a5,b5,c5,m6,returned⟩ }

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_return_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    ∃ l : Fin 2,
      l.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 ∧
      (rows.getD (base+21) []).take 7=[9,5,13,7,8,8,10] ∧
      (rows.getD (base+25) []).take 6=[8,12,14,13,10,1+l.val] ∧
      highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 8=0 ∧
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 8=0 ∧
      highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1 ∧
      highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=0 ∧
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 5=0 ∧
      (l.val=0 → highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) := by
  have record := caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  obtain ⟨f,g,h,i,j,k,l,a,b,c,m,p⟩ := record.future
  exact ⟨l,p.middle.lcut,p.q21,p.q25,
    p.early.fcut.symm.trans p.selected.1,
    p.early.gcut.symm.trans p.selected.2.1,
    p.middle.icut.symm.trans p.selected.2.2.1,
    p.middle.kcut.symm.trans p.selected.2.2.2,p.cut25_five,p.cut27_five,
    fun h0 => p.late.mcut.symm.trans (p.zero_route h0)⟩

theorem caps_low11_phase13_seven_ten_thirteen_eighteen_sixth_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
    (cut13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0)
    (cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0)
    (sixth17 : (rows.getD (base+17) []).getD 5 0=13)
    (eighteen : (rows.getD (base+17) []).getD 6 0=18) :
    (((rows.getD (base+25) []).getD 5 0=1 ∧
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=0 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1) ∨
    ((rows.getD (base+25) []).getD 5 0=2 ∧
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7=1)) ∧
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 5=0 := by
  have record := caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
    width rows hc base hb k11 hentry hfifth hsixth cut13 cut15 sixth17 eighteen
  obtain ⟨f,g,h,i,j,k,l,a,b,c,m,p⟩ := record.future
  have value25 : (rows.getD (base+25) []).getD 5 0=1+l.val :=
    take_value _ _ 6 5 (by decide) p.q25
  have choices : l.val=0 ∨ l.val=1 := by omega
  refine ⟨?_,p.cut25_five⟩
  rcases choices with hz | ho
  · exact Or.inl ⟨by omega,p.middle.lcut.symm.trans hz,
      p.late.mcut.symm.trans (p.zero_route hz)⟩
  · exact Or.inr ⟨by omega,p.middle.lcut.symm.trans ho⟩

#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_return_profile
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_return_ports
#print axioms caps_low11_phase13_seven_ten_thirteen_eighteen_sixth_pairs
end W20ScalarT240.Terminal13SevenTenThirteenEighteenReturn
