import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenTenClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenLowClosedActual
import P196.W20ScalarT240.Terminal57FiveNineReturnActual
import P196.W20ScalarT240.Terminal65SeventeenSixteenActual
import P196.W20ScalarT240.Terminal61EightTwelveFifteenClosedActual

namespace W20ScalarT240.Terminal57FiveFifteenTenClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenTenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenTenEdge

elab "p196FiveFifteenTenPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenTenPhaseLt

elab "p196FiveFifteenTenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenTenForward

elab "p196FiveFifteenTenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenTenValue

elab "p196FiveFifteenTenTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenTenTakeSucc

elab "p196FiveFifteenTenScalar56" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.scalar56_values)
private abbrev scalar56_values := p196FiveFifteenTenScalar56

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

theorem caps_phase61_eight_twelve_sixteen_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Nat) (hxlo : 7≤x) (hxhi : x≤10)
    (entry : (rows.getD (base+61) []).take 5=[7,8,12,16,x]) : False := by
  have hw5 := caps_width_five width rows hc
  have entry3 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  have entry4 : (rows.getD (base+61) []).take 4=[7,8,12,16] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  obtain ⟨w,A,B,C,D,prior⟩ := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 12 (Or.inr rfl) entry3
  have w16 : w.val=16 := prior.wval.trans (take_value _ _ 4 3 (by decide) entry4)
  have ports := sixteen_ports w.val A.val C.val D.val _ prior.selection w16
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
    prior.acut.symm.trans ports.1
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=0 :=
    prior.ccut.symm.trans ports.2
  let i : Fin 4 := ⟨x-7,by omega⟩
  have xi : 7+i.val=x := by dsimp [i]; omega
  have q61 : (rows.getD (base+61) []).take 5=[7,8,12,16,7+i.val] := by
    simpa only [xi] using entry
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=small62 i a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [q61,small62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=small63 i a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,small63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=small64 i a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,small64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=small65 i a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,small65] using out64
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ q61 a acut
  have first : (7+i.val+a.val)/10=0 := rec61.symm.trans cut61
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 4 hw5 _ q63 c ccut
  have third : ((small63 i a b).getD 4 0+c.val)/10=0 := rec63.symm.trans cut63
  have image := small_certificate i a b c d first third
  have q65three : (rows.getD (base+65) []).take 3=(small65 i a b c d).take 3 := by
    simpa only [List.take_take] using congrArg (List.take 3) q65
  rcases image with ⟨sixteen,high⟩ | ⟨seventeen,low⟩
  · have entry65 : (rows.getD (base+65) []).take 3=[5,17,16] :=
      q65three.trans sixteen
    have z16 : (rows.getD (base+65) []).getD 2 0=16 :=
      take_value _ _ 3 2 (by decide) entry65
    have values := Terminal65SeventeenSixteen.caps_phase65_third_sixteen_fourth_values
      width rows hc base hb z16
    rw [take_value _ _ 4 3 (by decide) q65] at values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at high values
    omega
  · have entry65 : (rows.getD (base+65) []).take 3=[5,17,17] :=
      q65three.trans seventeen
    have values := Terminal65SeventeenFourth.caps_phase65_seventeen_seventeen_fourth_values
      width rows hc base hb entry65
    rw [take_value _ _ 4 3 (by decide) q65] at values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low values
    omega

private theorem future_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 5=[8,9,5,15,10])
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0)
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1)
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0) :
    False := by
  have hfive : (rows.getD (base+57) []).getD 2 0=5 :=
    take_value _ _ 5 2 (by decide) entry
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let y0 := (rows.getD (base+57) []).getD 5 0
  have raw57 : (rows.getD (base+57) []).take 6=[8,9,5,15,10,y0] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [y0] :=
        take_succ_getD _ 5 (by rw [ports57.1]; omega)
      _ = [8,9,5,15,10,y0] := by rw [entry]
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have rec57 := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ raw57 a acut
  have first0 : (y0+a.val)/10=0 := rec57.symm.trans cut57
  let y : Fin 10 := ⟨y0,by omega⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,5,15,10,y.val] := raw57
  have q58 : (rows.getD (base+58) []).take 6=future58 y a := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,future58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=future59 y a b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,future59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=future60 y a b c := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
    simpa only [q59,future60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=future61 y a b c d := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    simpa only [q60,future61] using out60
  have first : (y.val+a.val)/10=0 := first0
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  have middle : ((future59 y a b).getD 5 0+c.val)/10=1 := rec59.symm.trans cut59
  have image := future_certificate y a b c d first middle
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have i4 : 4<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have rec61 := highCarryAt_eq (rows.getD (base+61) []) (scalarCarry (base+61)) 4 i4
  rw [cut61,take_value _ _ 5 4 (by decide) q61] at rec61
  have small : (future61 y a b c d).getD 4 0≤9 := by omega
  have interval : 7≤(future61 y a b c d).getD 4 0 ∧
      (future61 y a b c d).getD 4 0≤10 := by
    rcases image.2 with bounds | sixteen | seventeen
    · exact bounds
    · omega
    · omega
  have q61four : (rows.getD (base+61) []).take 4=[7,8,12,16] := by
    have cropped : (rows.getD (base+61) []).take 4=(future61 y a b c d).take 4 := by
      simpa only [List.take_take] using congrArg (List.take 4) q61
    exact cropped.trans image.1
  have q61literal : (rows.getD (base+61) []).take 5=
      [7,8,12,16,(future61 y a b c d).getD 4 0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++
          [(rows.getD (base+61) []).getD 4 0] := take_succ_getD _ 4 i4
      _ = _ := by rw [q61four,take_value _ _ 5 4 (by decide) q61]
  exact caps_phase61_eight_twelve_sixteen_small_fifth_excluded
    width rows hc base hb _ interval.1 interval.2 q61literal

theorem caps_phase57_five_fifteen_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hten : (rows.getD (base+57) []).getD 4 0=10) : False := by
  have cut4 := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
    width rows hc base hb hfive hfifteen
  obtain ⟨w,x,a,b,c,d,p⟩ := Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfifteen,cut4⟩)
  have w15 : w.val=15 := p.wval.trans hfifteen
  have x10 : x.val=10 := p.xval.trans hten
  have selected := ten_ports w.val x.val a.val b.val c.val _ p.selection w15 x10
  obtain ⟨r,A,B,C,D,later⟩ := p.later
  have rValue : r.val=15+c.val := later.wval.trans selected.2
  have cases : c.val=0 ∨ c.val=1 := by omega
  rcases cases with cZero | cOne
  · have r15 : r.val=15 := by omega
    have entry61 : (rows.getD (base+61) []).take 4=[7,8,12,15] := by
      simpa only [r15] using later.q61
    exact Terminal61EightTwelveFifteenClosed.caps_phase61_eight_twelve_fifteen_excluded
      width rows hc base hb entry61
  · have r16 : r.val=16 := by omega
    have ports := sixteen_ports r.val A.val C.val D.val _ later.selection r16
    have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
      later.acut.symm.trans ports.1
    have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 :=
      p.acut.symm.trans selected.1
    have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 :=
      p.ccut.symm.trans cOne
    have entry57 : (rows.getD (base+57) []).take 5=[8,9,5,15,10] := by
      simpa only [w15,x10] using p.q57
    exact future_ten_excluded width rows hc base hb entry57 cut57 cut59 cut61

theorem caps_phase57_five_fifteen_ten_prefix_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+57) []).take 5=[8,9,5,15,10]) : False :=
  caps_phase57_five_fifteen_ten_excluded width rows hc base hb
    (take_value _ _ 5 2 (by decide) entry)
    (take_value _ _ 5 3 (by decide) entry)
    (take_value _ _ 5 4 (by decide) entry)

theorem caps_phase57_five_fifteen_without_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    ∃ w x : Fin 19, ∃ a b c d : Fin 2,
      Terminal57FiveNineReturn.ActualProfile rows base w x a b c d ∧
      (x.val,a.val)∈[(9,1),(14,0),(14,1)] := by
  have cut4 := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
    width rows hc base hb hfive hfifteen
  obtain ⟨w,x,a,b,c,d,p⟩ := Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfifteen,cut4⟩)
  have w15 : w.val=15 := p.wval.trans hfifteen
  have notTen : x.val≠10 := by
    intro ten
    exact caps_phase57_five_fifteen_ten_excluded width rows hc base hb
      hfive hfifteen (p.xval.symm.trans ten)
  exact ⟨w,x,a,b,c,d,p,without_ten_pairs w.val x.val a.val b.val c.val _
    p.selection w15 notTen⟩

theorem caps_phase57_five_fifteen_without_ten_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    ((rows.getD (base+57) []).getD 4 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)∈
      [(9,1),(14,0),(14,1)] := by
  obtain ⟨w,x,a,b,c,d,p,selected⟩ := caps_phase57_five_fifteen_without_ten_profile
    width rows hc base hb hfive hfifteen
  simpa only [p.xval,p.acut] using selected

#print axioms caps_phase61_eight_twelve_sixteen_small_fifth_excluded
#print axioms caps_phase57_five_fifteen_ten_excluded
#print axioms caps_phase57_five_fifteen_ten_prefix_excluded
#print axioms caps_phase57_five_fifteen_without_ten_profile
#print axioms caps_phase57_five_fifteen_without_ten_pairs
end W20ScalarT240.Terminal57FiveFifteenTenClosed
