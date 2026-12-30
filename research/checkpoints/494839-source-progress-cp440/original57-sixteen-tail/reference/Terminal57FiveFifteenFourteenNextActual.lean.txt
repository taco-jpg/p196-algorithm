import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenHighClosedActual
import P196.W20ScalarT240.Terminal65SeventeenClean
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal57FiveFifteenFourteenNext
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenFourteenNextEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenFourteenNextEdge

elab "p196FiveFifteenFourteenNextPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenFourteenNextPhaseLt

elab "p196FiveFifteenFourteenNextForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenFourteenNextForward

elab "p196FiveFifteenFourteenNextValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenFourteenNextValue

elab "p196FiveFifteenFourteenNextTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenFourteenNextTakeSucc

elab "p196FiveFifteenFourteenNextScalar56" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.scalar56_values)
private abbrev scalar56_values := p196FiveFifteenFourteenNextScalar56

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by rw [ports.1]; omega
  calc
    _ = ((rows.getD t []).getD n 0+
      highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
        highCarryAt_eq _ _ n hi
    _ = _ := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem extend_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let x0 := (rows.getD t []).getD n 0
  have hn : n<(rows.getD t []).length := by rw [ports.1]; omega
  have qnext : (rows.getD t []).take (n+1)=p ++ [x0] := by
    rw [take_succ_getD _ n hn,hp]
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [qnext]; simp))
  exact ⟨⟨x0,Nat.lt_succ_of_le xb⟩,rfl,qnext⟩

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u r : Fin 19) (b k : Fin 2) : Prop where
  previous56 : ∃ v : Fin 19, ∃ B : Fin 2,
    Terminal55SevenFifth.Source56Profile rows base v B
  previous57 : ∃ w x : Fin 19, ∃ A B C D : Fin 2,
    Terminal57FiveNineReturn.ActualProfile rows base w x A B C D
  width7 : 7≤width
  uval : u.val=(rows.getD (base+56) []).getD 5 0
  rval : r.val=(rows.getD (base+56) []).getD 6 0
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  kcut : k.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  q56six : (rows.getD (base+56) []).take 6=[14,12,15,9,5,u.val]
  q56seven : (rows.getD (base+56) []).take 7=[14,12,15,9,5,u.val,r.val]
  q57five : (rows.getD (base+57) []).take 5=[8,9,5,15,14]
  q57six : (rows.getD (base+57) []).take 6=extended57 u.val r k
  source_link : (r.val+k.val)/10=b.val
  source_cases : (u.val=9 ∧ b.val=0) ∨ u.val=18
  cut57_five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0
  same_old : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  sixth57 : (rows.getD (base+57) []).getD 5 0=8 ∨
    (rows.getD (base+57) []).getD 5 0=9

theorem caps_phase57_five_fifteen_fourteen_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    ∃ u r : Fin 19, ∃ b k : Fin 2,
      IncomingProfile width rows base u r b k := by
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  obtain ⟨w,x,A,B,C,D,old,selected⟩ :=
    Terminal57FiveFifteenFourteenHighClosed.caps_phase57_five_fifteen_without_high_fourteen_profile
      width rows hc base hb hfive hfifteen
  have w15 : w.val=15 := old.wval.trans hfifteen
  have x14 : x.val=14 := old.xval.trans hfourteen
  have A0 : A.val=0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    omega
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 :=
    old.acut.symm.trans A0
  have sameBits : C.val=B.val :=
    low_ports w.val x.val A.val B.val C.val _ old.selection w15 x14 A0
  have sameOld : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5 :=
    old.ccut.symm.trans (sameBits.trans old.bcut)
  have q57five : (rows.getD (base+57) []).take 5=[8,9,5,15,14] := by
    simpa only [w15,x14] using old.q57
  obtain ⟨v,B56,previous⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have fourth57 : (rows.getD (base+57) []).getD 3 0=10+v.val :=
    take_value _ _ 4 3 (by decide) previous.fixed57
  have v5 : v.val=5 := by rw [hfifteen] at fourth57; omega
  have q56five : (rows.getD (base+56) []).take 5=[14,12,15,9,5] := by
    simpa only [v5] using previous.q56
  obtain ⟨u,uval,q56six⟩ := extend_one width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 5 hw6 _ q56five
  obtain ⟨b,bcut,out56six⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have image57 : (rows.getD (base+57) []).take 5=incoming57 u b := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) b.val).take 5 at out56six
    simpa only [q56six,incoming57] using out56six
  have target : (incoming57 u b).getD 4 0=14 :=
    (take_value _ _ 5 4 (by decide) image57).symm.trans hfourteen
  have cases := incoming_sixth_cases u b target
  have hw7 : 7≤width := by
    by_cases h6 : width=6
    · have boundary := caps_scalar_tail width rows hc (base+56)
        (phase_lt base 56 hb (by decide))
      have last : (rows.getD (base+56) []).getD 5 0=scalar (base+56) := by
        simpa only [tailDigit,h6] using boundary
      have physical : u.val∈[14,2,8] := by
        rw [uval,last]
        exact scalar56_values base hb
      have values : u.val=9 ∨ u.val=18 := by
        rcases cases with nine | eighteen
        · exact Or.inl nine.1
        · exact Or.inr eighteen
      exact False.elim (sixth_not_physical u.val values physical)
    · omega
  obtain ⟨r,rval,q56seven⟩ := extend_one width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 6 hw7 _ q56six
  obtain ⟨k,kcut,out56seven⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57six : (rows.getD (base+57) []).take 6=extended57 u.val r k := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) k.val).take 6 at out56seven
    simpa only [q56seven,extended57] using out56seven
  have recurrence := actual_cut width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 6 hw7 _ q56seven k kcut
  have source : (r.val+k.val)/10=b.val := recurrence.symm.trans bcut.symm
  have lower : 8≤(extended57 u.val r k).getD 5 0 := by
    rcases cases with nine | eighteen
    · rw [nine.1]
      exact nine_lower r k (source.trans nine.2)
    · rw [eighteen]
      exact eighteen_lower r k
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have rec57 := highCarryAt_eq (rows.getD (base+57) []) (scalarCarry (base+57)) 5
    (by rw [ports57.1]; omega)
  have upper : (rows.getD (base+57) []).getD 5 0≤9 := by
    rw [cut57] at rec57
    omega
  have actualLower : 8≤(rows.getD (base+57) []).getD 5 0 := by
    rw [take_value _ _ 6 5 (by decide) q57six]
    exact lower
  exact ⟨u,r,b,k,{
    previous56 := ⟨v,B56,previous⟩
    previous57 := ⟨w,x,A,B,C,D,old⟩
    width7 := hw7
    uval := uval
    rval := rval
    bcut := bcut
    kcut := kcut
    q56six := q56six
    q56seven := q56seven
    q57five := q57five
    q57six := q57six
    source_link := source
    source_cases := cases
    cut57_five := cut57
    same_old := sameOld
    sixth57 := by omega }⟩

structure FutureProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (a b c d : Fin 2) : Prop where
  incoming : ∃ u r : Fin 19, ∃ B K : Fin 2,
    IncomingProfile width rows base u r B K
  width7 : 7≤width
  ival : 8+i.val=(rows.getD (base+57) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q57 : (rows.getD (base+57) []).take 6=[8,9,5,15,14,8+i.val]
  q58 : (rows.getD (base+58) []).take 6=row58 i a
  q59 : (rows.getD (base+59) []).take 6=row59 i a b
  q60 : (rows.getD (base+60) []).take 6=row60 i a b c
  q61 : (rows.getD (base+61) []).take 5=row61 i a b c d
  source_gate : (8+i.val+a.val)/10=0
  middle_gate : ((row59 i a b).getD 5 0+c.val)/10=
    ((row58 i a).getD 5 0+b.val)/10
  selected : FutureResult i a b c d

theorem caps_phase57_five_fifteen_fourteen_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    ∃ i : Fin 2, ∃ a b c d : Fin 2,
      FutureProfile width rows base i a b c d := by
  obtain ⟨u,r,B,K,p⟩ := caps_phase57_five_fifteen_fourteen_incoming_profile
    width rows hc base hb hfive hfifteen hfourteen
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width7
  have choice : ∃ i : Fin 2, 8+i.val=(rows.getD (base+57) []).getD 5 0 := by
    rcases p.sixth57 with eight | nine
    · exact ⟨0,eight.symm⟩
    · exact ⟨1,nine.symm⟩
  obtain ⟨i,ival⟩ := choice
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have q57 : (rows.getD (base+57) []).take 6=[8,9,5,15,14,8+i.val] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++
          [(rows.getD (base+57) []).getD 5 0] :=
        take_succ_getD _ 5 (by rw [ports57.1]; omega)
      _ = _ := by rw [p.q57five,←ival]
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 i a := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 i a b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=row60 i a b c := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 i a b c d := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    simpa only [q60,row61] using out60
  have rec57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 a acut
  have first : (8+i.val+a.val)/10=0 := rec57.symm.trans p.cut57_five
  have rec58 := actual_cut width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 5 hw6 _ q58 b bcut
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  have middle : ((row59 i a b).getD 5 0+c.val)/10=
      ((row58 i a).getD 5 0+b.val)/10 :=
    rec59.symm.trans (p.same_old.trans rec58)
  exact ⟨i,a,b,c,d,{
    incoming := ⟨u,r,B,K,p⟩
    width7 := p.width7
    ival := ival
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    source_gate := first
    middle_gate := middle
    selected := future_certificate i a b c d first middle }⟩

private theorem high_late_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw5 : 5≤width) (i : Fin 2)
    (entry61 : (rows.getD (base+61) []).take 5=[7,8,12,14,14+i.val]) :
    i.val=1 ∧
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1 := by
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=high62 i a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [entry61,high62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=high63 i a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,high63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=high64 i a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,high64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=high65 i a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,high65] using out64
  have result := high_certificate i a b c d
  have entry65 : (rows.getD (base+65) []).take 3=[5,17,11] := by
    have cropped : (rows.getD (base+65) []).take 3=(high65 i a b c d).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q65
    exact cropped.trans result.1
  have values := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
    width rows hc base hb entry65
  rw [take_value _ _ 4 3 (by decide) q65] at values
  have selected := result.2 values
  exact ⟨selected.1,acut.symm.trans selected.2.1⟩

theorem caps_phase60_five_nine_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry60 : (rows.getD (base+60) []).take 6=[11,14,3,9,5,9])
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1)
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1) :
    False := by
  obtain ⟨s,sval,q60⟩ := extend_one width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ entry60
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have q61 : (rows.getD (base+61) []).take 6=blocked61 s k := by
    change (rows.getD (base+61) []).take 6=
      (step 60 ((rows.getD (base+60) []).take 7) k.val).take 6 at out60
    simpa only [q60,blocked61] using out60
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6,
    Nat.lt_succ_of_le (ports61.2.2.2.2.1 6)⟩
  have ecut : e.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6 := rfl
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ q60 k kcut
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 (Nat.le_trans (by decide : 6≤7) hw7)
    _ q61 e ecut
  have selected := blocked_certificate s k e
    (rec60.symm.trans cut60) (rec61.symm.trans cut61)
  have fixed60 : (rows.getD (base+60) []).take 7=[11,14,3,9,5,9,9] := by
    simpa only [selected.1] using q60
  have high60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1 :=
    kcut.symm.trans selected.2.1
  have high61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1 :=
    ecut.symm.trans selected.2.2
  have low60 : lowCarryAt (rows.getD (base+60) []) (leftLow (base+60) (cut (base+60))) 7=0 := by
    change (norm ((rows.getD (base+60) []).take 7) (leftLow (base+60) (cut (base+60)))).2=0
    rw [fixed60]
    exact blocked_low _ (leftLow_le_one _ _)
  have previous : highDigitAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0 := by
    rw [highDigitAt_eq _ _ 6 (by rw [ports60.1]; omega),
      take_value _ _ 7 6 (by decide) fixed60,high60]
  have next59 : (base+59+1)%240=base+60 := by omega
  have next60 : (base+60+1)%240=base+61 := by omega
  have pred60 : base+60-1=base+59 := by omega
  have edge59 : edgeB width (base+60-1) (rows.getD (base+59) []) (rows.getD (base+60) [])=true := by
    simpa only [pred60,next59] using
      actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have edge60 : edgeB width (base+60) (rows.getD (base+60) []) (rows.getD (base+61) [])=true := by
    simpa only [next60] using
      actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide))
  have clock59 : clock (base+60-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance59 : advance (base+60-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clock60 : clock (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance60 : advance (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnTrap.moving_no_trap width (base+60)
    (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
    edge59 edge60 clock59 advance59 clock60 advance60 7 (by decide) hw7
    low60 high60 (by simpa only [next60] using high61) previous

structure LowLateProfile (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,8,12,11,11]
  q62 : (rows.getD (base+62) []).take 5=low62 a
  q63 : (rows.getD (base+63) []).take 5=low63 a b
  q64 : (rows.getD (base+64) []).take 5=low64 a b c
  q65 : (rows.getD (base+65) []).take 4=low65 a b c d
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65SeventeenClean.ActualProfile rows base w A B C D
  selected : a.val=1 ∧ c.val=0 ∧ low65 a b c d=[5,17,17,7]

private theorem low_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (entry61 : (rows.getD (base+61) []).take 5=[7,8,12,11,11]) :
    ∃ a b c d : Fin 2, LowLateProfile rows base a b c d := by
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=low62 a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [entry61,low62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=low63 a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,low63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=low64 a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,low64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=low65 a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,low65] using out64
  have result := low_certificate a b c d
  have entry65 : (rows.getD (base+65) []).take 3=[5,17,17] := by
    have cropped : (rows.getD (base+65) []).take 3=(low65 a b c d).take 3 := by
      simpa only [List.take_take] using congrArg (List.take 3) q65
    exact cropped.trans result.1
  obtain ⟨w,A,B,C,D,clean⟩ :=
    Terminal65SeventeenClean.caps_phase65_seventeen_seventeen_clean_profile
      width rows hc base hb entry65
  have values := (Terminal65SeventeenClean.good_ports w.val A.val C.val _ clean.selected).1
  have value : w.val=(low65 a b c d).getD 3 0 :=
    clean.prior.trace.wval.trans (take_value _ _ 4 3 (by decide) q65)
  rw [value] at values
  exact ⟨a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := entry61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    later65 := ⟨w,A,B,C,D,clean⟩
    selected := result.2 values }⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  previous : ∃ i : Fin 2, ∃ a b c d : Fin 2,
    FutureProfile width rows base i a b c d
  later : ∃ a b c d : Fin 2, LowLateProfile rows base a b c d
  width7 : 7≤width
  q57 : (rows.getD (base+57) []).take 6=[8,9,5,15,14,9]
  q60 : (rows.getD (base+60) []).take 6=[11,14,3,9,2,18]
  q61 : (rows.getD (base+61) []).take 5=[7,8,12,11,11]
  q65 : (rows.getD (base+65) []).take 4=[5,17,17,7]
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0
  cut58_six : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=0
  cut59_six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=0
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1
  cut63_five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0

theorem caps_phase57_five_fifteen_fourteen_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    ActualProfile width rows base := by
  obtain ⟨i,a,b,c,d,p⟩ := caps_phase57_five_fifteen_fourteen_future_profile
    width rows hc base hb hfive hfifteen hfourteen
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width7
  rcases p.selected with high | low
  · rcases high with ⟨i0,a1,c1,q60high,q61high⟩
    have entry60 := p.q60.trans q60high
    have entry61 := p.q61.trans q61high
    have highPorts := high_late_ports width rows hc base hb hw5 d entry61
    exact False.elim (caps_phase60_five_nine_high_excluded width rows hc base hb
      p.width7 entry60 (p.dcut.symm.trans highPorts.1) highPorts.2)
  · rcases low with ⟨i1,a0,b0,c0,q60low,q61low⟩
    have entry61 := p.q61.trans q61low
    obtain ⟨A,B,C,D,later⟩ := low_late_profile width rows hc base hb hw5 entry61
    have q57 : (rows.getD (base+57) []).take 6=[8,9,5,15,14,9] := by
      simpa only [i1] using p.q57
    exact {
      previous := ⟨i,a,b,c,d,p⟩
      later := ⟨A,B,C,D,later⟩
      width7 := p.width7
      q57 := q57
      q60 := p.q60.trans q60low
      q61 := entry61
      q65 := later.q65.trans later.selected.2.2
      cut57_six := p.acut.symm.trans a0
      cut58_six := p.bcut.symm.trans b0
      cut59_six := p.ccut.symm.trans c0
      cut61_five := later.acut.symm.trans later.selected.1
      cut63_five := later.ccut.symm.trans later.selected.2.1 }

theorem caps_phase57_five_fifteen_fourteen_sixth_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    (rows.getD (base+57) []).getD 5 0=9 := by
  have p := caps_phase57_five_fifteen_fourteen_next_profile
    width rows hc base hb hfive hfifteen hfourteen
  exact take_value _ _ 6 5 (by decide) p.q57

theorem caps_phase57_five_fifteen_fourteen_next_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    (rows.getD (base+61) []).take 5=[7,8,12,11,11] ∧
    (rows.getD (base+65) []).take 4=[5,17,17,7] ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 := by
  have p := caps_phase57_five_fifteen_fourteen_next_profile
    width rows hc base hb hfive hfifteen hfourteen
  exact ⟨p.q61,p.q65,p.cut61_five,p.cut63_five⟩

#print axioms caps_phase57_five_fifteen_fourteen_incoming_profile
#print axioms caps_phase57_five_fifteen_fourteen_future_profile
#print axioms caps_phase60_five_nine_high_excluded
#print axioms caps_phase57_five_fifteen_fourteen_next_profile
#print axioms caps_phase57_five_fifteen_fourteen_sixth_nine
#print axioms caps_phase57_five_fifteen_fourteen_next_ports
end W20ScalarT240.Terminal57FiveFifteenFourteenNext
