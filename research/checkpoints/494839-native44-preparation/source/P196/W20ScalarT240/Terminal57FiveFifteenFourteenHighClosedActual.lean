import Lean
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenHighClosedAlgebra
import P196.W20ScalarT240.Terminal57FiveFifteenTenClosedActual

namespace W20ScalarT240.Terminal57FiveFifteenFourteenHighClosed
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFifteenFourteenHighEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFifteenFourteenHighEdge

elab "p196FiveFifteenFourteenHighPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFifteenFourteenHighPhaseLt

elab "p196FiveFifteenFourteenHighForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFifteenFourteenHighForward

elab "p196FiveFifteenFourteenHighValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFifteenFourteenHighValue

elab "p196FiveFifteenFourteenHighTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFifteenFourteenHighTakeSucc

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

private theorem future_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry58 : (rows.getD (base+58) []).take 5=[16,18,11,11,10])
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1)
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0) :
    False := by
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  let u0 := (rows.getD (base+58) []).getD 5 0
  have raw58 : (rows.getD (base+58) []).take 6=[16,18,11,11,10,u0] := by
    calc
      _ = (rows.getD (base+58) []).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports58.1]; omega)
      _ = [16,18,11,11,10,u0] := by rw [entry58]
  have ub : u0≤18 := ports58.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw58]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have q58 : (rows.getD (base+58) []).take 6=[16,18,11,11,10,u.val] := raw58
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 u b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have q60 : (rows.getD (base+60) []).take 6=row60 u b c := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 u b c d := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    simpa only [q60,row61] using out60
  have rec59 := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  have middle : ((row59 u b).getD 5 0+c.val)/10=1 := rec59.symm.trans cut59
  have image := certificate u b c d middle
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have i4 : 4<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have rec61 := highCarryAt_eq (rows.getD (base+61) []) (scalarCarry (base+61)) 4 i4
  rw [cut61,take_value _ _ 5 4 (by decide) q61] at rec61
  have small : (row61 u b c d).getD 4 0≤9 := by omega
  have interval : 7≤(row61 u b c d).getD 4 0 ∧
      (row61 u b c d).getD 4 0≤10 := by
    rcases image.2 with bounds | sixteen | seventeen
    · exact ⟨bounds.1,Nat.le_trans bounds.2 (by decide)⟩
    · omega
    · omega
  have q61four : (rows.getD (base+61) []).take 4=[7,8,12,16] := by
    have cropped : (rows.getD (base+61) []).take 4=(row61 u b c d).take 4 := by
      simpa only [List.take_take] using congrArg (List.take 4) q61
    exact cropped.trans image.1
  have q61literal : (rows.getD (base+61) []).take 5=
      [7,8,12,16,(row61 u b c d).getD 4 0] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++
          [(rows.getD (base+61) []).getD 4 0] := take_succ_getD _ 4 i4
      _ = _ := by rw [q61four,take_value _ _ 5 4 (by decide) q61]
  exact Terminal57FiveFifteenTenClosed.caps_phase61_eight_twelve_sixteen_small_fifth_excluded
    width rows hc base hb _ interval.1 interval.2 q61literal

theorem caps_phase57_five_fifteen_fourteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14)
    (hcut : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1) :
    False := by
  have cut4 := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
    width rows hc base hb hfive hfifteen
  obtain ⟨w,x,a,b,c,d,p⟩ := Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfifteen,cut4⟩)
  have w15 : w.val=15 := p.wval.trans hfifteen
  have x14 : x.val=14 := p.xval.trans hfourteen
  have a1 : a.val=1 := p.acut.trans hcut
  have selected := high_ports w.val x.val a.val b.val c.val _ p.selection w15 x14 a1
  obtain ⟨r,A,B,C,D,later⟩ := p.later
  have rValue : r.val=15+c.val := later.wval.trans selected
  have cases : c.val=0 ∨ c.val=1 := by omega
  rcases cases with cZero | cOne
  · have r15 : r.val=15 := by omega
    have entry61 : (rows.getD (base+61) []).take 4=[7,8,12,15] := by
      simpa only [r15] using later.q61
    exact Terminal61EightTwelveFifteenClosed.caps_phase61_eight_twelve_fifteen_excluded
      width rows hc base hb entry61
  · have r16 : r.val=16 := by omega
    have ports := Terminal57FiveFifteenTenClosed.sixteen_ports
      r.val A.val C.val D.val _ later.selection r16
    have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 :=
      later.acut.symm.trans ports.1
    have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 :=
      p.ccut.symm.trans cOne
    have xFixed : x=(14 : Fin 19) := Fin.ext x14
    have aFixed : a=(1 : Fin 2) := Fin.ext a1
    have entry58 : (rows.getD (base+58) []).take 5=[16,18,11,11,10] := by
      have q := p.q58
      rw [w15,xFixed,aFixed] at q
      exact q.trans fixed58
    exact future_high_excluded width rows hc base hb
      (Terminal55SevenFifth.caps_phase57_five_width_six width rows hc base hb hfive)
      entry58 cut59 cut61

theorem caps_phase57_five_fifteen_without_high_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    ∃ w x : Fin 19, ∃ a b c d : Fin 2,
      Terminal57FiveNineReturn.ActualProfile rows base w x a b c d ∧
      (x.val,a.val)∈[(9,1),(14,0)] := by
  obtain ⟨w,x,a,b,c,d,p,selected⟩ :=
    Terminal57FiveFifteenTenClosed.caps_phase57_five_fifteen_without_ten_profile
      width rows hc base hb hfive hfifteen
  have notHigh : ¬(x.val=14 ∧ a.val=1) := by
    intro high
    exact caps_phase57_five_fifteen_fourteen_high_excluded width rows hc base hb
      hfive hfifteen (p.xval.symm.trans high.1) (p.acut.symm.trans high.2)
  exact ⟨w,x,a,b,c,d,p,without_high_pairs x.val a.val selected notHigh⟩

theorem caps_phase57_five_fifteen_fourteen_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15)
    (hfourteen : (rows.getD (base+57) []).getD 4 0=14) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 := by
  obtain ⟨w,x,a,b,c,d,p,selected⟩ :=
    caps_phase57_five_fifteen_without_high_fourteen_profile
      width rows hc base hb hfive hfifteen
  have x14 : x.val=14 := p.xval.trans hfourteen
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  have zero : a.val=0 := by omega
  exact p.acut.symm.trans zero

#print axioms caps_phase57_five_fifteen_fourteen_high_excluded
#print axioms caps_phase57_five_fifteen_without_high_fourteen_profile
#print axioms caps_phase57_five_fifteen_fourteen_cut_zero
end W20ScalarT240.Terminal57FiveFifteenFourteenHighClosed
