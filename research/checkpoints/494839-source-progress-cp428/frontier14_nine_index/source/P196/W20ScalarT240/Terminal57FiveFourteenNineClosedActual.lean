import Lean
import P196.W20ScalarT240.Terminal57FiveFourteenNineClosedAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal56FifteenTenClosedActual

namespace W20ScalarT240.Terminal57FiveFourteenNineClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196FiveFourteenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196FiveFourteenEdge

elab "p196FiveFourteenPhaseLt" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.phase_lt)
private abbrev phase_lt := p196FiveFourteenPhaseLt

elab "p196FiveFourteenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196FiveFourteenForward

elab "p196FiveFourteenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196FiveFourteenValue

elab "p196FiveFourteenTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196FiveFourteenTakeSucc

private theorem extend_three_to_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 6≤width)
    (p : List Nat) (hp : (rows.getD t []).take 3=p) :
    ∃ x v y : Fin 19, (rows.getD t []).take 6=p ++ [x.val,v.val,y.val] ∧
      x.val=(rows.getD t []).getD 3 0 ∧
      v.val=(rows.getD t []).getD 4 0 ∧
      y.val=(rows.getD t []).getD 5 0 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let x0 := (rows.getD t []).getD 3 0
  let v0 := (rows.getD t []).getD 4 0
  let y0 := (rows.getD t []).getD 5 0
  have h3 : 3<(rows.getD t []).length := by rw [ports.1]; omega
  have h4 : 4<(rows.getD t []).length := by rw [ports.1]; omega
  have h5 : 5<(rows.getD t []).length := by rw [ports.1]; omega
  have q6 : (rows.getD t []).take 6=p ++ [x0,v0,y0] := by
    rw [take_succ_getD _ 5 h5,take_succ_getD _ 4 h4,
      take_succ_getD _ 3 h3,hp] <;>
      simp only [List.append_assoc,List.cons_append,List.nil_append]
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [q6]; simp))
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [q6]; simp))
  have yb : y0≤18 := ports.2.2.1 y0
    (List.mem_of_mem_take (by rw [q6]; simp))
  exact ⟨⟨x0,Nat.lt_succ_of_le xb⟩,⟨v0,Nat.lt_succ_of_le vb⟩,
    ⟨y0,Nat.lt_succ_of_le yb⟩,q6,rfl,rfl,rfl⟩

structure Incoming54Profile (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x p y : Fin 19) (a : Fin 2) : Prop where
  global : Terminal56FifteenGlobal.ActualProfile rows base
  xval : x.val=(rows.getD (base+54) []).getD 3 0
  pval : p.val=(rows.getD (base+54) []).getD 4 0
  yval : y.val=(rows.getD (base+54) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
  q54 : (rows.getD (base+54) []).take 6=source54 j x.val p.val y.val
  q55 : (rows.getD (base+55) []).take 6=image55 j x.val p.val y.val a.val

/-- Full same-row predecessor data. All numerical bounds are carried by the
finite coordinates, and the original five caller supplies width internally. -/
theorem caps_phase57_five_incoming54_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ∃ j : Fin 3, ∃ x p y : Fin 19, ∃ a : Fin 2,
      Incoming54Profile rows base j x p y a := by
  have hw := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have global := Terminal56FifteenGlobal.caps_fifteen_global_profile
    width rows hc base hb
  obtain ⟨j,head54⟩ :=
    Terminal56FifteenTenClosed.profile_phase54_three_prefixes rows base global
  obtain ⟨x,p,y,q54,xval,pval,yval⟩ := extend_three_to_six width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) hw _ head54
  obtain ⟨a,acut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw 6 (by decide)
  have q55 : (rows.getD (base+55) []).take 6=image55 j x.val p.val y.val a.val := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) a.val).take 6 at out54
    simpa only [q54,image55,source54] using out54
  exact ⟨j,x,p,y,a,{
    global := global,
    xval := xval,
    pval := pval,
    yval := yval,
    acut := acut,
    q54 := q54,
    q55 := q55 }⟩

/-- The original five branch supplies width internally. Both adjacent fifth
values use the same actual54 inlet, without identifying it with an old cut. -/
theorem caps_phase55_fourteen_fifth_nine_or_ten_sixth_bound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (k : Nat) (hk : k=9 ∨ k=10)
    (entry55 : (rows.getD (base+55) []).take 5=[7,6,7,14,k]) :
    (rows.getD (base+55) []).getD 5 0≤k+2 := by
  obtain ⟨j,x,p,y,a,incoming⟩ :=
    caps_phase57_five_incoming54_profile width rows hc base hb hfive
  have q55 := incoming.q55
  have fourth55 : (rows.getD (base+55) []).getD 3 0=14 :=
    take_value _ _ 5 3 (by decide) entry55
  have fifth55 : (rows.getD (base+55) []).getD 4 0=k :=
    take_value _ _ 5 4 (by decide) entry55
  have fourthImage := take_value _ _ 6 3 (by decide) q55
  have fifthImage := take_value _ _ 6 4 (by decide) q55
  have sixthImage := take_value _ _ 6 5 (by decide) q55
  have bound := incoming_fifth_bounds j x.val p.val y.val a.val k
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ p.isLt)
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ a.isLt)
    hk (fourthImage.symm.trans fourth55) (fifthImage.symm.trans fifth55)
  rw [sixthImage]
  exact bound.2.2

theorem caps_phase55_fourteen_nine_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 5=[7,6,7,14,9]) :
    (rows.getD (base+55) []).getD 5 0≤11 :=
  caps_phase55_fourteen_fifth_nine_or_ten_sixth_bound
    width rows hc base hb hfive 9 (Or.inl rfl) entry55

theorem caps_phase55_fourteen_ten_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 5=[7,6,7,14,10]) :
    (rows.getD (base+55) []).getD 5 0≤12 :=
  caps_phase55_fourteen_fifth_nine_or_ten_sixth_bound
    width rows hc base hb hfive 10 (Or.inr rfl) entry55

private theorem ten_cut_one (e : Nat)
    (h : (10,e)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)]) :
    e=1 := by
  simpa using h

/-- The complete original five-return profile is used at the same actual57
row. The final obstruction is its physical cut4 recurrence, not a free suffix. -/
theorem caps_phase57_five_source55_fourteen_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (entry55 : (rows.getD (base+55) []).take 5=[7,6,7,14,9]) : False := by
  have hw := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have upper := caps_phase55_fourteen_nine_sixth_upper
    width rows hc base hb hfive entry55
  have prior := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
    width rows hc base hb hfive
  obtain ⟨z0,x,w,A,B,old⟩ := prior.prior.incoming
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  have h4 : 4<(rows.getD (base+55) []).length := by rw [ports55.1]; omega
  have h5 : 5<(rows.getD (base+55) []).length := by rw [ports55.1]; omega
  have fifth55 : (rows.getD (base+55) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) entry55
  have link4 := highCarryAt_eq (rows.getD (base+55) [])
    (scalarCarry (base+55)) 4 h4
  have cut55five : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 5=1 := by
    rw [fifth55,old.cut55_four] at link4
    have bit := ports55.2.2.2.2.1 5
    omega
  let z : Fin 12 := ⟨(rows.getD (base+55) []).getD 5 0,Nat.lt_succ_of_le upper⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,7,14,9,z.val] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [z.val] := take_succ_getD _ 5 h5
      _ = [7,6,7,14,9,z.val] :=
        congrArg (fun q : List Nat => q ++ [z.val]) entry55
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw 5 (by decide)
  have link5 : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 5=(z.val+c.val)/10 := by
    calc
      _ = ((rows.getD (base+55) []).getD 5 0+
          highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6)/10 :=
        highCarryAt_eq _ _ 5 h5
      _ = (z.val+c.val)/10 := by rw [←ccut]
  have source : (z.val+c.val)/10=1 := link5.symm.trans cut55five
  have small := small_forward z c d source
  have q56 : (rows.getD (base+56) []).take 6=small56 z c := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
    simpa only [q55,small56] using out55
  have q57 : (rows.getD (base+57) []).take 5=small57 z c d := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) d.val).take 5 at out56
    simpa only [q56,small57] using out56
  have displayed : (rows.getD (base+57) []).take 5=
      [8,9,5,10,smallU z.val c.val] := q57.trans small.2.2
  have fourth57 : (rows.getD (base+57) []).getD 3 0=10 :=
    take_value _ _ 5 3 (by decide) displayed
  have fifth57 : (rows.getD (base+57) []).getD 4 0=smallU z.val c.val :=
    take_value _ _ 5 4 (by decide) displayed
  have cut57four : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=1 := by
    apply ten_cut_one
    simpa only [fourth57] using prior.remaining
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have h57 : 4<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  have cut57fiveBound := ports57.2.2.2.2.1 5
  have finalLink : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=
      (smallU z.val c.val+
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)/10 := by
    calc
      _ = ((rows.getD (base+57) []).getD 4 0+
          highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)/10 :=
        highCarryAt_eq _ _ 4 h57
      _ = _ := by rw [fifth57]
  have zero : (smallU z.val c.val+
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)/10=0 := by
    have hu := small.1
    omega
  exact Nat.zero_ne_one ((finalLink.trans zero).symm.trans cut57four)

#print axioms caps_phase57_five_incoming54_profile
#print axioms caps_phase55_fourteen_fifth_nine_or_ten_sixth_bound
#print axioms caps_phase55_fourteen_nine_sixth_upper
#print axioms caps_phase55_fourteen_ten_sixth_upper
#print axioms caps_phase57_five_source55_fourteen_nine_excluded
end W20ScalarT240.Terminal57FiveFourteenNineClosed
