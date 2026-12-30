import Lean
import P196.W20ScalarT240.Terminal61EightTwelveElevenSmallAlgebra
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal65SeventeenSixteenActual
import P196.W20ScalarT240.Terminal65SeventeenClean
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Terminal57FiveThirteenIncomingActual
import P196.W20ScalarT240.Terminal57FiveHighMiddleActual

namespace W20ScalarT240.Terminal61EightTwelveElevenSmall
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196EightTwelveElevenSmallEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196EightTwelveElevenSmallEdge
elab "p196EightTwelveElevenSmallPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.phase_lt)
private abbrev phase_lt := p196EightTwelveElevenSmallPhase
elab "p196EightTwelveElevenSmallForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_forward)
private abbrev actual_forward := p196EightTwelveElevenSmallForward
elab "p196EightTwelveElevenSmallValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196EightTwelveElevenSmallValue
elab "p196EightTwelveElevenSmallTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196EightTwelveElevenSmallTakeSucc
elab "p196EightTwelveElevenSmallCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196EightTwelveElevenSmallCut

def LaterProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  ((Q rows base 65).getD 2 0=16 ∧
    ∃ w : Fin 19, ∃ A B C D : Fin 2,
      Terminal65SeventeenSixteen.ActualProfile rows base w A B C D) ∨
  ((Q rows base 65).getD 2 0=17 ∧
    ∃ w : Fin 19, ∃ A B C D : Fin 2,
      Terminal65SeventeenClean.ActualProfile rows base w A B C D)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior61 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 12 w A B C D
  later65 : LaterProfile rows base
  width_five : 5≤width
  xval : x.val=(Q rows base 61).getD 4 0
  upper : x.val≤12
  acut : a.val=H rows base 61 5
  bcut : b.val=H rows base 62 5
  ccut : c.val=H rows base 63 5
  dcut : d.val=H rows base 64 5
  q61 : (Q rows base 61).take 5=[7,8,12,11,x.val]
  q62 : (Q rows base 62).take 5=row62 x.val a
  q63 : (Q rows base 63).take 5=row63 x.val a b
  q64 : (Q rows base 64).take 5=row64 x.val a b c
  q65 : (Q rows base 65).take 4=row65 x.val a b c d
  second65 : (Q rows base 65).getD 1 0=17
  third65 : (Q rows base 65).getD 2 0=16 ∨ (Q rows base 65).getD 2 0=17
  later : Later (row65 x.val a b c d)
  selected : x.val≠11 → Result x.val a b c d

theorem caps_phase61_eight_twelve_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,8,12,11])
    (upper : (Q rows base 61).getD 4 0≤12) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile width rows base x a b c d := by
  have entry3 : (Q rows base 61).take 3=[7,8,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨w,A,B,C,D,prior⟩ :=
    Terminal61EightFourth.caps_phase61_eight_fourth_profile
      width rows hc base hb 12 (Or.inr rfl) entry3
  have w11 : w.val=11 :=
    prior.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have sourceEntry := prior.entry
  rw [w11] at sourceEntry
  have second65 : (Q rows base 65).getD 1 0=17 :=
    eleven_second A.val _ (Nat.le_of_lt_succ A.isLt) sourceEntry
  have sourceSelection := prior.selection
  rw [w11] at sourceSelection
  have third65 : (Q rows base 65).getD 2 0=16 ∨
      (Q rows base 65).getD 2 0=17 :=
    eleven_third A.val C.val D.val _ (Nat.le_of_lt_succ D.isLt) sourceSelection
  obtain ⟨y,z,K,L,M,N,prior65⟩ := prior.prior.later65
  have y17 : y.val=17 := prior65.second65_eq.trans second65
  have entry65 : (Q rows base 65).take 3=
      [5,17,(Q rows base 65).getD 2 0] := by
    simpa only [y17,prior65.third65_eq] using prior65.prefix65
  have retained65 : LaterProfile rows base := by
    rcases third65 with h16 | h17
    · left
      refine ⟨h16,?_⟩
      exact Terminal65SeventeenSixteen.caps_phase65_third_sixteen_profile
        width rows hc base hb h16
    · right
      refine ⟨h17,?_⟩
      have fixed65 : (Q rows base 65).take 3=[5,17,17] := by
        simpa only [h17] using entry65
      exact Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
        width rows hc base hb fixed65
  have hw5 := caps_width_five width rows hc
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have index4 : 4<(Q rows base 61).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  let x0 := (Q rows base 61).getD 4 0
  have q61wide : (Q rows base 61).take 5=[7,8,12,11,x0] := by
    rw [take_succ_getD _ 4 index4,entry]
    rfl
  have xb : x0≤18 := ports61.2.2.1 x0
    (List.mem_of_mem_take (by rw [q61wide]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q61 : (Q rows base 61).take 5=[7,8,12,11,x.val] := q61wide
  have xupper : x.val≤12 := upper
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (Q rows base 62).take 5=row62 x.val a := by
    change (Q rows base 62).take 5=
      (step 61 ((Q rows base 61).take 5) a.val).take 5 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (Q rows base 63).take 5=row63 x.val a b := by
    change (Q rows base 63).take 5=
      (step 62 ((Q rows base 62).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (Q rows base 64).take 5=row64 x.val a b c := by
    change (Q rows base 64).take 5=
      (step 63 ((Q rows base 63).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (Q rows base 65).take 4=row65 x.val a b c d := by
    change (Q rows base 65).take 4=
      (step 64 ((Q rows base 64).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have value2 : (Q rows base 65).getD 2 0=(row65 x.val a b c d).getD 2 0 :=
    take_value _ _ 4 2 (by decide) q65
  have value3 : (Q rows base 65).getD 3 0=(row65 x.val a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q65
  have later : Later (row65 x.val a b c d) := by
    rcases retained65 with ⟨h16,r,E,F,G,J,p⟩ | ⟨h17,r,E,F,G,J,p⟩
    · have values := Terminal65SeventeenSixteen.selected_values
        r.val E.val G.val _ p.selected
      have actualValues : (Q rows base 65).getD 3 0∈[2,3,6,7,8] := by
        simpa only [p.trace.wval] using values
      exact Or.inl ⟨value2.symm.trans h16,by simpa only [value3] using actualValues⟩
    · have values := (Terminal65SeventeenClean.good_ports
        r.val E.val G.val _ p.selected).1
      have actualValues : (Q rows base 65).getD 3 0∈[2,3,7] := by
        simpa only [p.prior.trace.wval] using values
      exact Or.inr ⟨value2.symm.trans h17,by simpa only [value3] using actualValues⟩
  exact ⟨x,a,b,c,d,{
    prior61 := ⟨w,A,B,C,D,prior⟩
    later65 := retained65
    width_five := hw5
    xval := rfl
    upper := xupper
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    second65 := second65
    third65 := third65
    later := later
    selected := fun hne => certificate x.val xupper hne a b c d later }⟩

theorem caps_phase64_eighteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry64 : (Q rows base 64).take 5=[15,9,7,18,9])
    (cut64 : H rows base 64 5=0)
    (entry65 : (Q rows base 65).take 4=[5,17,16,8]) : False := by
  have hw5 := caps_width_five width rows hc
  have third65 : (Q rows base 65).getD 2 0=16 :=
    take_value _ _ 4 2 (by decide) entry65
  have fourth65 : (Q rows base 65).getD 3 0=8 :=
    take_value _ _ 4 3 (by decide) entry65
  have targetPorts := Terminal65SeventeenSixteen.caps_phase65_sixteen_eight_ports
    width rows hc base hb third65 fourth65
  have before : base+64-1=base+63 := by omega
  have next63 : (base+63+1)%240=base+64 := by omega
  have next64 : (base+64+1)%240=base+65 := by omega
  have edge63 := actual_edge width rows hc (base+63)
    (phase_lt base 63 hb (by decide))
  have edge64 := actual_edge width rows hc (base+64)
    (phase_lt base 64 hb (by decide))
  rw [next63] at edge63
  rw [next64] at edge64
  have ports64 := edge_ports width (base+64) _ _ edge64
  have lowBound : leftLow (base+64) (cut (base+64))≤1 := by
    simpa only [lowCarryAt_zero] using ports64.2.2.2.1 0
  have low64 : lowCarryAt (Q rows base 64)
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    change (norm ((Q rows base 64).take 5)
      (leftLow (base+64) (cut (base+64)))).2=1
    rw [entry64]
    exact low_five _ lowBound
  have index4 : 4<(Q rows base 64).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have value4 : (Q rows base 64).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) entry64
  have previous : highDigitAt (Q rows base 64) (scalarCarry (base+64)) (5-1)=9 := by
    change highDigitAt (Q rows base 64) (scalarCarry (base+64)) 4=9
    rw [highDigitAt_eq _ _ 4 index4,value4]
    change (9+H rows base 64 5)%10=9
    rw [cut64]
  have edgeA : edgeB width (base+64-1) (Q rows base 63) (Q rows base 64)=true := by
    simpa only [before] using edge63
  have clockA : clock (base+64-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+64-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have target : highCarryAt (Q rows base 65)
      (scalarCarry ((base+64+1)%240)) (5-1)=0 := by
    simpa only [next64] using targetPorts.1
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (Q rows base 63) (Q rows base 64) (Q rows base 65)
    edgeA edge64 clockA advanceA clockB advanceB 5 (by decide)
    hw5 low64 cut64 target previous

theorem caps_phase61_eight_twelve_eleven_small
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,8,12,11])
    (upper : (Q rows base 61).getD 4 0≤12) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base x a b c d ∧ (x.val=10 ∨ x.val=11) := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase61_eight_twelve_eleven_profile width rows hc base hb entry upper
  have values : x.val=10 ∨ x.val=11 := by
    by_cases h11 : x.val=11
    · exact Or.inr h11
    · rcases p.selected h11 with bad | good
      · have entry64 : (Q rows base 64).take 5=[15,9,7,18,9] :=
          p.q64.trans bad.2.2.2.1
        have entry65 : (Q rows base 65).take 4=[5,17,16,8] :=
          p.q65.trans bad.2.2.2.2
        have cut64 : H rows base 64 5=0 := p.dcut.symm.trans bad.2.2.1
        exact False.elim (caps_phase64_eighteen_nine_excluded
          width rows hc base hb entry64 cut64 entry65)
      · exact Or.inl good.1
  exact ⟨x,a,b,c,d,p,values⟩

structure Incoming60Profile (width : Nat) (rows : List (List Nat)) (base v : Nat)
    (u : Fin 19) (e : Fin 2) : Prop where
  width_six : 6≤width
  source_values : v=2 ∨ v=11
  uval : u.val=(Q rows base 60).getD 5 0
  ecut : e.val=H rows base 60 6
  q60 : (Q rows base 60).take 6=[11,14,3,18,v,u.val]
  q61 : (Q rows base 61).take 5=
    (step 60 [11,14,3,18,v,u.val] e.val).take 5
  upper : (Q rows base 61).getD 4 0≤12

theorem caps_phase60_eighteen_small
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width) (v : Nat) (hv : v=2 ∨ v=11)
    (entry : (Q rows base 60).take 5=[11,14,3,18,v]) :
    ∃ u : Fin 19, ∃ e : Fin 2, Incoming60Profile width rows base v u e := by
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have index5 : 5<(Q rows base 60).length := by
    rw [ports60.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  let u0 := (Q rows base 60).getD 5 0
  have q60wide : (Q rows base 60).take 6=[11,14,3,18,v,u0] := by
    rw [take_succ_getD _ 5 index5,entry]
    rfl
  have ub : u0≤18 := ports60.2.2.1 u0
    (List.mem_of_mem_take (by rw [q60wide]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q60 : (Q rows base 60).take 6=[11,14,3,18,v,u.val] := q60wide
  obtain ⟨e,ecut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (Q rows base 61).take 5=
      (step 60 [11,14,3,18,v,u.val] e.val).take 5 := by
    change (Q rows base 61).take 5=
      (step 60 ((Q rows base 60).take 6) e.val).take 5 at out60
    simpa only [q60] using out60
  have value4 : (Q rows base 61).getD 4 0=
      ((step 60 [11,14,3,18,v,u.val] e.val).take 5).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q61
  have upper : (Q rows base 61).getD 4 0≤12 := by
    rw [value4]
    exact incoming_upper v hv u e
  exact ⟨u,e,{
    width_six := hw6
    source_values := hv
    uval := rfl
    ecut := ecut
    q60 := q60
    q61 := q61
    upper := upper }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  incoming57 : ∃ u : Fin 19, ∃ a b : Fin 2,
    Terminal57FiveThirteenIncoming.ActualProfile width rows base u a b
  middle57 : ∃ w x v : Fin 19, ∃ a b c d : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x v a b c d
  source60 : ∃ v : Nat, ∃ u : Fin 19, ∃ e : Fin 2,
    Incoming60Profile width rows base v u e
  width_six : 6≤width
  q60 : (Q rows base 60).take 5=[11,14,3,18,2] ∨
    (Q rows base 60).take 5=[11,14,3,18,11]
  q61 : (Q rows base 61).take 4=[7,8,12,11]
  future61 : ∃ x : Fin 19, ∃ a b c d : Fin 2,
    ActualProfile width rows base x a b c d ∧ (x.val=10 ∨ x.val=11)

theorem caps_phase57_five_thirteen_return_eleven_small
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 3 0=11) :
    OriginalProfile width rows base ∧
      ((Q rows base 61).getD 4 0=10 ∨ (Q rows base 61).getD 4 0=11) := by
  obtain ⟨u0,a0,b0,incoming⟩ :=
    Terminal57FiveThirteenIncoming.caps_phase57_five_thirteen_incoming_profile
      width rows hc base hb hfive hthirteen
  obtain ⟨w,x,v,a,b,c,d,middle⟩ :=
    Terminal57FiveHighMiddle.caps_phase57_five_high_middle_profile
      width rows hc base hb hfive (Or.inl ⟨hthirteen,incoming.source_cut⟩)
  have w13 : w.val=13 := middle.wval.trans hthirteen
  have lower : 7≤v.val := middle.lower13 w13
  have selected := middle.selection
  rw [heleven] at selected
  have ports := middle_eleven_ports v.val c.val _ lower selected
  have fixed :
      ((Q rows base 60).take 5=[11,14,3,18,2] ∨
       (Q rows base 60).take 5=[11,14,3,18,11]) ∧
      (Q rows base 61).take 4=[7,8,12,11] := by
    rcases ports.2 with ⟨hv,hc0⟩ | ⟨hv,hc1⟩
    · have vv : v=(11 : Fin 19) := Fin.ext hv
      have cc : c=(0 : Fin 2) := Fin.ext hc0
      have q60 : (Q rows base 60).take 5=[11,14,3,18,2] :=
        middle.q60.trans (by simpa only [vv,cc] using middle_eleven_zero)
      have q61 : (Q rows base 61).take 4=[7,8,12,11] :=
        middle.q61.trans (by simpa only [vv,cc] using middle_eleven_zero_return d)
      exact ⟨Or.inl q60,q61⟩
    · have vv : v=(15 : Fin 19) := Fin.ext hv
      have cc : c=(1 : Fin 2) := Fin.ext hc1
      have q60 : (Q rows base 60).take 5=[11,14,3,18,11] :=
        middle.q60.trans (by simpa only [vv,cc] using middle_fifteen_one)
      have q61 : (Q rows base 61).take 4=[7,8,12,11] :=
        middle.q61.trans (by simpa only [vv,cc] using middle_fifteen_one_return d)
      exact ⟨Or.inr q60,q61⟩
  obtain ⟨v60,hv60,entry60⟩ :
      ∃ v60 : Nat, (v60=2 ∨ v60=11) ∧
        (Q rows base 60).take 5=[11,14,3,18,v60] := by
    rcases fixed.1 with h2 | h11
    · exact ⟨2,Or.inl rfl,h2⟩
    · exact ⟨11,Or.inr rfl,h11⟩
  obtain ⟨u,e,p60⟩ := caps_phase60_eighteen_small width rows hc base hb
    incoming.width_six v60 hv60 entry60
  obtain ⟨X,A,B,C,D,future,values⟩ :=
    caps_phase61_eight_twelve_eleven_small width rows hc base hb fixed.2 p60.upper
  have actualValues : (Q rows base 61).getD 4 0=10 ∨
      (Q rows base 61).getD 4 0=11 := by
    simpa only [future.xval] using values
  exact ⟨{
    incoming57 := ⟨u0,a0,b0,incoming⟩
    middle57 := ⟨w,x,v,a,b,c,d,middle⟩
    source60 := ⟨v60,u,e,p60⟩
    width_six := incoming.width_six
    q60 := fixed.1
    q61 := fixed.2
    future61 := ⟨X,A,B,C,D,future,values⟩ },actualValues⟩

#print axioms caps_phase61_eight_twelve_eleven_profile
#print axioms caps_phase64_eighteen_nine_excluded
#print axioms caps_phase61_eight_twelve_eleven_small
#print axioms caps_phase60_eighteen_small
#print axioms caps_phase57_five_thirteen_return_eleven_small
end W20ScalarT240.Terminal61EightTwelveElevenSmall
