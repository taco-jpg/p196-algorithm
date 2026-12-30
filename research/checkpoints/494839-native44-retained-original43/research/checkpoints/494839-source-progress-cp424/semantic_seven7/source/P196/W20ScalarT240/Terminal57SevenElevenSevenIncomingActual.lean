import Lean
import P196.W20ScalarT240.Terminal57SevenElevenSevenIncomingAlgebra
import P196.W20ScalarT240.Terminal57SevenElevenThreeClosedActual
import P196.W20ScalarT240.Terminal57SevenNineBoundedActual
import P196.W20ScalarT240.Terminal57SevenNineNineClosedActual

namespace W20ScalarT240.Terminal57SevenElevenSevenIncoming
open ColumnNormalization Terminal76Boundary
open Terminal56SixSixteenSixteenTwoEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SevenIncomingPhaseEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenThreeClosedActual
    `W20ScalarT240.Terminal57SevenElevenThreeClosed.phase_edge)
private abbrev phase_edge := p196SevenIncomingPhaseEdge
elab "p196SevenIncomingValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_value)
private abbrev take_value := p196SevenIncomingValue
elab "p196SevenIncomingExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56FifteenProfileActual
    `W20ScalarT240.Terminal56FifteenProfile.take_succ_getD)
private abbrev take_succ_getD := p196SevenIncomingExtend
elab "p196SevenIncomingExtendFive" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenElevenThreeClosedActual
    `W20ScalarT240.Terminal57SevenElevenThreeClosed.extend_five)
private abbrev extend_five := p196SevenIncomingExtendFive
elab "p196SevenIncomingBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal53IncomingBoundsActual
    `W20ScalarT240.Terminal53IncomingBounds.getD_bound)
private abbrev getD_bound := p196SevenIncomingBound
elab "p196SevenIncomingForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57SevenFourthFifthActual
    `W20ScalarT240.Terminal57SevenFourthFifth.actual_forward)
private abbrev actual_forward := p196SevenIncomingForward

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w r : Fin 19) (D E : Fin 2) : Prop where
  prior : Terminal57SevenElevenThreeClosed.ActualProfile width rows base
  earlier : ∃ a b c d : Fin 2,
    Terminal57SevenElevenEightClosed.NextProfile width rows base a b c d
  incoming52 : ∃ s t u v W : Fin 19, ∃ d e : Fin 2,
    Terminal57SevenElevenFourClosed.IncomingProfile width rows base s t u v W d e
  future57 : ∃ z : Fin 19, ∃ a b c d : Fin 2,
    Terminal57SevenFourthFifth.ActualProfile rows base z a b c d
  width_seven : 7≤width
  q53 : (Q rows base 53).take 5=[12,14,12,11,13]
  q54 : (Q rows base 54).take 5=[5,10,6,4,8]
  q55 : (Q rows base 55).take 5=[7,6,7,10,12]
  q56 : (Q rows base 56).take 5=[14,12,15,1,6]
  cut53_five : H rows base 53 5=1
  cut55_five : H rows base 55 5=1
  wval : w.val=(Q rows base 56).getD 5 0
  rval : r.val=(Q rows base 56).getD 6 0
  Dcut : D.val=H rows base 56 6
  Ecut : E.val=H rows base 56 7
  q56six : (Q rows base 56).take 6=[14,12,15,1,6,w.val]
  q56seven : (Q rows base 56).take 7=[14,12,15,1,6,w.val,r.val]
  image56five : (Q rows base 57).take 5=
    (step 56 [14,12,15,1,6,w.val] D.val).take 5
  image56six : (Q rows base 57).take 6=
    (step 56 [14,12,15,1,6,w.val,r.val] E.val).take 6
  linked56_six : D.val=(r.val+E.val)/10
  fifth57 : (Q rows base 57).getD 4 0=
    w.val%10+(6+(w.val+D.val)/10)%10
  sixth57 : (Q rows base 57).getD 5 0=
    (r.val+w.val/10)%10+(w.val+(r.val+E.val)/10)%10
  nine_source56 : (Q rows base 57).getD 4 0=9 → w.val=3 ∨ w.val=12
  ten_source56 : (Q rows base 57).getD 4 0=10 → w.val=4 ∨ w.val=13
  nine_lower57 : (Q rows base 57).getD 4 0=9 → 10≤(Q rows base 57).getD 5 0
  nine_upper57 : (Q rows base 57).getD 4 0=9 → (Q rows base 57).getD 5 0≤13
  ten_upper57 : (Q rows base 57).getD 4 0=10 → (Q rows base 57).getD 5 0≤14
  nine_future : (Q rows base 57).getD 4 0=9 →
    H rows base 58 5=0 ∧ H rows base 59 5=1 ∧
    (Q rows base 58).take 5=[16,18,14,15,9] ∧
    (Q rows base 59).take 5=[15,16,14,11,5] ∧
    (Q rows base 60).take 5=[11,14,10,3,12] ∧
    (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0

theorem caps_phase57_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) :
    ∃ w r : Fin 19, ∃ D E : Fin 2, ActualProfile width rows base w r D E := by
  have old := Terminal57SevenElevenThreeClosed.caps_phase57_seven_refined_profile
    width rows hc base hb entry57
  obtain ⟨a,b,c,d,next⟩ := old.prior.prior.next
  have middle := next.linked55
  rw [next.fifth55,next.fifth54] at middle
  have last := next.fourth57.symm.trans old.fourth57
  rw [next.fifth56,next.fifth55,next.fifth54] at last
  have forced := seven_ports ((Q rows base 53).getD 4 0) a.val b.val c.val d.val
    next.fifth53_upper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) next.linked53 middle last
  rcases forced with ⟨z13,a1,c1,U8,V12,W6⟩
  have value54 : (Q rows base 54).getD 4 0=8 := next.fifth54.trans U8
  have value55 : (Q rows base 55).getD 4 0=12 := by
    have h := next.fifth55
    rw [next.fifth54] at h
    exact h.trans V12
  have value56 : (Q rows base 56).getD 4 0=6 := by
    have h := next.fifth56
    rw [next.fifth55,next.fifth54] at h
    exact h.trans W6
  have q53 : (Q rows base 53).take 5=[12,14,12,11,13] := by
    simpa only [z13] using next.q53
  have q54 : (Q rows base 54).take 5=[5,10,6,4,8] := by
    simpa only [value54] using next.q54
  have q55 : (Q rows base 55).take 5=[7,6,7,10,12] := by
    simpa only [value55] using next.q55
  have q56 : (Q rows base 56).take 5=[14,12,15,1,6] := by
    simpa only [value56] using next.q56
  have cut53 : H rows base 53 5=1 := next.acut.symm.trans a1
  have cut55 : H rows base 55 5=1 := next.ccut.symm.trans c1
  obtain ⟨s,t,u,v,W,f,g,inc⟩ :=
    Terminal57SevenElevenFourClosed.caps_phase53_twelve_eleven_thirteen_sixth_profile
      width rows hc base hb q53
  have hw6 := inc.width_six
  have hw7 : 7≤width := by
    by_cases hw : width=6
    · have b80 : base=80 := (inc.boundary hw).1
      have tail54 := caps_scalar_tail width rows hc (base+54) (by omega)
      have tail55 := caps_scalar_tail width rows hc (base+55) (by omega)
      change (Q rows base 54).getD (width-1) 0=scalar (base+54) at tail54
      change (Q rows base 55).getD (width-1) 0=scalar (base+55) at tail55
      have scalar54 : scalar (base+54)=14 := by rw [b80]
      have scalar55 : scalar (base+55)=10 := by rw [b80]
      rw [hw,scalar54] at tail54
      rw [hw,scalar55] at tail55
      change (Q rows base 54).getD 5 0=14 at tail54
      change (Q rows base 55).getD 5 0=10 at tail55
      have ports54 := edge_ports width (base+54) _ _
        (phase_edge width rows hc base hb 54 (by decide))
      have q54six : (Q rows base 54).take 6=[5,10,6,4,8,14] := by
        have h := extend_five _ _ (by rw [ports54.1]; exact hw6) q54
        simpa only [tail54] using h
      obtain ⟨B,Bcut,out54⟩ := actual_forward width rows hc base hb
        54 (by decide) 6 (by decide) hw6 6 (by decide)
      change (Q rows base 55).take 6=
        (step 54 ((Q rows base 54).take 6) B.val).take 6 at out54
      rw [q54six] at out54
      have value := (take_value _ _ 6 5 (by decide) out54).trans
        (boundary55_sixth B.val (Nat.le_of_lt_succ B.isLt))
      omega
    · omega

  have ports56 := edge_ports width (base+56) _ _
    (phase_edge width rows hc base hb 56 (by decide))
  let w : Fin 19 := ⟨(Q rows base 56).getD 5 0,by
    have bound := getD_bound (Q rows base 56) 5 ports56.2.2.1
    omega⟩
  let r : Fin 19 := ⟨(Q rows base 56).getD 6 0,by
    have bound := getD_bound (Q rows base 56) 6 ports56.2.2.1
    omega⟩
  have wval : w.val=(Q rows base 56).getD 5 0 := rfl
  have rval : r.val=(Q rows base 56).getD 6 0 := rfl
  have q56six : (Q rows base 56).take 6=[14,12,15,1,6,w.val] :=
    extend_five _ _ (by rw [ports56.1]; exact hw6) q56
  have q56seven : (Q rows base 56).take 7=[14,12,15,1,6,w.val,r.val] := by
    calc
      _ = (Q rows base 56).take 6 ++ [(Q rows base 56).getD 6 0] :=
        take_succ_getD _ 6 (by rw [ports56.1]; omega)
      _ = [14,12,15,1,6,w.val,r.val] := by rw [q56six]
  obtain ⟨D,Dcut,out56five⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  obtain ⟨E,Ecut,out56six⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  change (Q rows base 57).take 5=
    (step 56 ((Q rows base 56).take 6) D.val).take 5 at out56five
  change (Q rows base 57).take 6=
    (step 56 ((Q rows base 56).take 7) E.val).take 6 at out56six
  have imageFive : (Q rows base 57).take 5=
      (step 56 [14,12,15,1,6,w.val] D.val).take 5 := by
    simpa only [q56six] using out56five
  have imageSix : (Q rows base 57).take 6=
      (step 56 [14,12,15,1,6,w.val,r.val] E.val).take 6 := by
    simpa only [q56seven] using out56six
  have linked : D.val=(r.val+E.val)/10 := by
    have hi : 6<(Q rows base 56).length := by rw [ports56.1]; omega
    have h := highCarryAt_eq (Q rows base 56) (scalarCarry (base+56)) 6 hi
    change H rows base 56 6=((Q rows base 56).getD 6 0+H rows base 56 7)/10 at h
    rw [←Dcut,←rval,←Ecut] at h
    exact h
  have fifth : (Q rows base 57).getD 4 0=
      w.val%10+(6+(w.val+D.val)/10)%10 :=
    (take_value _ _ 5 4 (by decide) imageFive).trans (moving_fifth_image _ _)
  have sixth : (Q rows base 57).getD 5 0=
      (r.val+w.val/10)%10+(w.val+(r.val+E.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) imageSix).trans (moving_sixth_image _ _ _)
  have nineSource : (Q rows base 57).getD 4 0=9 → w.val=3 ∨ w.val=12 := by
    intro hn
    exact nine_source w.val D.val (Nat.le_of_lt_succ w.isLt)
      (Nat.le_of_lt_succ D.isLt) (fifth.symm.trans hn)
  have tenSource : (Q rows base 57).getD 4 0=10 → w.val=4 ∨ w.val=13 := by
    intro ht
    exact ten_source w.val D.val (Nat.le_of_lt_succ w.isLt)
      (Nat.le_of_lt_succ D.isLt) (fifth.symm.trans ht)
  have nineUpper : (Q rows base 57).getD 4 0=9 → (Q rows base 57).getD 5 0≤13 := by
    intro hn
    rw [sixth]
    exact nine_next_upper w.val r.val E.val (nineSource hn)
      (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ E.isLt)
  have tenUpper : (Q rows base 57).getD 4 0=10 → (Q rows base 57).getD 5 0≤14 := by
    intro ht
    rw [sixth]
    exact ten_next_upper w.val r.val E.val (tenSource ht)
      (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ E.isLt)
  obtain ⟨z,A,B,C,F,later⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb old.entry57
  have future : (Q rows base 57).getD 4 0=9 →
      H rows base 58 5=0 ∧ H rows base 59 5=1 ∧
      (Q rows base 58).take 5=[16,18,14,15,9] ∧
      (Q rows base 59).take 5=[15,16,14,11,5] ∧
      (Q rows base 60).take 5=[11,14,10,3,12] ∧
      (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0 := by
    intro hn
    have z9 : z.val=9 := later.zval.trans hn
    have entry9 : (Q rows base 57).take 5=[8,9,7,7,9] := by
      simpa only [z9] using later.q57
    exact Terminal57SevenNineBounded.caps_phase57_seven_nine_bounded_future
      width rows hc base hb entry9 (nineUpper hn)
  have nineLower : (Q rows base 57).getD 4 0=9 → 10≤(Q rows base 57).getD 5 0 := by
    intro hn
    have z9 : z.val=9 := later.zval.trans hn
    have pairs := Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ later.scalar
    have A1 : A.val=1 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
      omega
    have cut57 : H rows base 57 5=1 := later.acut.symm.trans A1
    have entry9 : (Q rows base 57).take 5=[8,9,7,7,9] := by
      simpa only [z9] using later.q57
    have ports57 := edge_ports width (base+57) _ _
      (phase_edge width rows hc base hb 57 (by decide))
    have notNine : (Q rows base 57).getD 5 0≠9 := by
      intro h9
      have entrySix : (Q rows base 57).take 6=[8,9,7,7,9,9] := by
        have h := extend_five _ _ (by rw [ports57.1]; exact hw6) entry9
        simpa only [h9] using h
      exact Terminal57SevenNineNineClosed.caps_phase57_seven_nine_nine_excluded
        width rows hc base hb entrySix
    have hi : 5<(Q rows base 57).length := by rw [ports57.1]; omega
    have linked57 := highCarryAt_eq (Q rows base 57) (scalarCarry (base+57)) 5 hi
    change H rows base 57 5=((Q rows base 57).getD 5 0+H rows base 57 6)/10 at linked57
    rw [cut57] at linked57
    have bound57 := ports57.2.2.2.2.1 6
    change H rows base 57 6≤1 at bound57
    omega
  exact ⟨w,r,D,E,{
    prior := old
    earlier := ⟨a,b,c,d,next⟩
    incoming52 := ⟨s,t,u,v,W,f,g,inc⟩
    future57 := ⟨z,A,B,C,F,later⟩
    width_seven := hw7
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    cut53_five := cut53
    cut55_five := cut55
    wval := wval
    rval := rval
    Dcut := Dcut
    Ecut := Ecut
    q56six := q56six
    q56seven := q56seven
    image56five := imageFive
    image56six := imageSix
    linked56_six := linked
    fifth57 := fifth
    sixth57 := sixth
    nine_source56 := nineSource
    ten_source56 := tenSource
    nine_lower57 := nineLower
    nine_upper57 := nineUpper
    ten_upper57 := tenUpper
    nine_future := future }⟩

theorem caps_phase57_seven_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7]) : 7≤width := by
  obtain ⟨w,r,D,E,p⟩ := caps_phase57_seven_incoming_profile width rows hc base hb entry57
  exact p.width_seven

theorem caps_phase57_seven_nine_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (Q rows base 57).take 3=[8,9,7])
    (nine : (Q rows base 57).getD 4 0=9) :
    10≤(Q rows base 57).getD 5 0 ∧ (Q rows base 57).getD 5 0≤13 ∧
    H rows base 58 5=0 ∧ H rows base 59 5=1 ∧
    (Q rows base 58).take 5=[16,18,14,15,9] ∧
    (Q rows base 59).take 5=[15,16,14,11,5] ∧
    (Q rows base 60).take 5=[11,14,10,3,12] ∧
    (Q rows base 61).take 4=[7,6,4,6] ∧ H rows base 64 3=0 := by
  obtain ⟨w,r,D,E,p⟩ := caps_phase57_seven_incoming_profile width rows hc base hb entry57
  exact ⟨p.nine_lower57 nine,p.nine_upper57 nine,p.nine_future nine⟩

#print axioms caps_phase57_seven_incoming_profile
#print axioms caps_phase57_seven_width_seven
#print axioms caps_phase57_seven_nine_future
end W20ScalarT240.Terminal57SevenElevenSevenIncoming
