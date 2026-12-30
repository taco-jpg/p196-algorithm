import Lean
import P196.W20ScalarT240.Terminal57SevenTenClosedAlgebra
import P196.W20ScalarT240.Terminal61SixFourEightSmallActual
import P196.W20ScalarT240.Terminal57SevenSevenCarryRefinedActual
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal57SevenTenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SevenTenClosedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196SevenTenClosedEdge
elab "p196SevenTenClosedPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.phase_lt)
private abbrev phase_lt := p196SevenTenClosedPhase
elab "p196SevenTenClosedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_forward)
private abbrev actual_forward := p196SevenTenClosedForward
elab "p196SevenTenClosedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196SevenTenClosedValue
elab "p196SevenTenClosedTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196SevenTenClosedTakeSucc
elab "p196SevenTenClosedCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196SevenTenClosedCut

structure Trace (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57SevenSevenCarryRefined.RefinedProfile rows base z A B C D
  width_six : 6≤width
  yval : y.val=(Q rows base 57).getD 5 0
  q57 : (Q rows base 57).take 6=[8,9,7,7,10,y.val]
  q58 : (Q rows base 58).take 6=row58 y.val a
  q59 : (Q rows base 59).take 6=row59 y.val a b
  q60 : (Q rows base 60).take 6=row60 y.val a b c
  q61 : (Q rows base 61).take 5=row61 y.val a b c d
  q61four : (Q rows base 61).take 4=[7,6,4,8]
  acut : a.val=H rows base 57 6
  bcut : b.val=H rows base 58 6
  ccut : c.val=H rows base 59 6
  dcut : d.val=H rows base 60 6
  cut57_five : H rows base 57 5=0
  cut59_five : H rows base 59 5=1
  first : (y.val+a.val)/10=0
  middle : ((row59 y.val a b).getD 5 0+c.val)/10=1
  y_le_nine : y.val≤9
  selected : Exit (row58 y.val a) (row59 y.val a b)
    (row60 y.val a b c) (row61 y.val a b c d) b.val c.val d.val

theorem caps_phase57_seven_ten_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,10]) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, Trace width rows base y a b c d := by
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have hw6 := Terminal57SevenFourthRefined.caps_phase57_seven_fourth_width_six
    width rows hc base hb entry4
  obtain ⟨z,A,B,C,D,old⟩ :=
    Terminal57SevenSevenCarryRefined.caps_phase57_seven_seven_carry_profile
      width rows hc base hb entry4
  have z10 : z.val=10 := old.prior.zval.trans
    (take_value _ _ 5 4 (by decide) entry)
  have pairs := Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ old.prior.scalar
  have A0 : A.val=0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
    omega
  have future := old.ten_future z10
  have cut57 : H rows base 57 5=0 := old.prior.acut.symm.trans A0
  have cut59 : H rows base 59 5=1 := old.prior.ccut.symm.trans future.1
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let y0 := (Q rows base 57).getD 5 0
  have q57wide : (Q rows base 57).take 6=[8,9,7,7,10,y0] := by
    rw [take_succ_getD _ 5 (by rw [ports57.1]; omega),entry]
  have yb : y0≤18 := ports57.2.2.1 y0
    (List.mem_of_mem_take (by rw [q57wide]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q57 : (Q rows base 57).take 6=[8,9,7,7,10,y.val] := q57wide
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q58 : (Q rows base 58).take 6=row58 y.val a := by
    change (Q rows base 58).take 6=
      (step 57 ((Q rows base 57).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  have q59 : (Q rows base 59).take 6=row59 y.val a b := by
    change (Q rows base 59).take 6=
      (step 58 ((Q rows base 58).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  have q60 : (Q rows base 60).take 6=row60 y.val a b c := by
    change (Q rows base 60).take 6=
      (step 59 ((Q rows base 59).take 6) c.val).take 6 at out59
    simpa only [q59,row60] using out59
  have q61 : (Q rows base 61).take 5=row61 y.val a b c d := by
    change (Q rows base 61).take 5=
      (step 60 ((Q rows base 60).take 6) d.val).take 5 at out60
    simpa only [q60,row61] using out60
  have first := actual_cut width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 a acut
  change H rows base 57 5=(y.val+a.val)/10 at first
  rw [cut57] at first
  have middle := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  rw [cut59] at middle
  have y9 : y.val≤9 := by omega
  exact ⟨y,a,b,c,d,{
    prior := ⟨z,A,B,C,D,old⟩
    width_six := hw6
    yval := rfl
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    q61four := future.2.1
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut57_five := cut57
    cut59_five := cut59
    first := first.symm
    middle := middle.symm
    y_le_nine := y9
    selected := certificate y.val y9 a b c d first.symm middle.symm }⟩

theorem high_sixty_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q59 : (Q rows base 59).take 6=[15,16,14,11,6,9])
    (q60 : (Q rows base 60).take 6=[11,14,10,3,14,9])
    (cut59 : H rows base 59 6=1) (cut60 : H rows base 60 6=1)
    (cut61 : H rows base 61 5=1) : False := by
  have before : base+60-1=base+59 := by omega
  have next59 : (base+59+1)%240=base+60 := by omega
  have next60 : (base+60+1)%240=base+61 := by omega
  have edge59 := actual_edge width rows hc (base+59)
    (phase_lt base 59 hb (by decide))
  have edge60 := actual_edge width rows hc (base+60)
    (phase_lt base 60 hb (by decide))
  rw [next59] at edge59
  rw [next60] at edge60
  have ports59 := edge_ports width (base+59) _ _ edge59
  have ports60 := edge_ports width (base+60) _ _ edge60
  have l59 : leftLow (base+59) (cut (base+59))≤1 := by
    simpa only [lowCarryAt_zero] using ports59.2.2.2.1 0
  have l60 : leftLow (base+60) (cut (base+60))≤1 := by
    simpa only [lowCarryAt_zero] using ports60.2.2.2.1 0
  have low59 : lowCarryAt (Q rows base 59)
      (leftLow (base+59) (cut (base+59))) 6=0 := by
    change (norm ((Q rows base 59).take 6)
      (leftLow (base+59) (cut (base+59)))).2=0
    rw [q59]
    exact (low_ports _ l59).1
  have low60 : lowCarryAt (Q rows base 60)
      (leftLow (base+60) (cut (base+60))) 6=1 := by
    change (norm ((Q rows base 60).take 6)
      (leftLow (base+60) (cut (base+60)))).2=1
    rw [q60]
    exact (low_ports _ l60).2.1
  have index5 : 5<(Q rows base 60).length := by rw [ports60.1]; omega
  have value5 : (Q rows base 60).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q60
  have previous : highDigitAt (Q rows base 60) (scalarCarry (base+60)) (6-1)=0 := by
    change highDigitAt (Q rows base 60) (scalarCarry (base+60)) 5=0
    rw [highDigitAt_eq _ _ 5 index5,value5,cut60]
  have edgeA : edgeB width (base+60-1) (Q rows base 59) (Q rows base 60)=true := by
    simpa only [before] using edge59
  have clockA : clock (base+60-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+60-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have lowA : lowCarryAt (Q rows base 59)
      (leftLow (base+60-1) (cut (base+60-1))) 6=0 := by
    simpa only [before] using low59
  have highA : highCarryAt (Q rows base 59) (scalarCarry (base+60-1)) 6=1 := by
    simpa only [before] using cut59
  have target : highCarryAt (Q rows base 61)
      (scalarCarry ((base+60+1)%240)) (6-1)=1 := by
    simpa only [next60] using cut61
  exact MovingColumnDeadEnds.moving_no_high_dead_end width (base+60)
    (Q rows base 59) (Q rows base 60) (Q rows base 61)
    edgeA edge60 clockA advanceA clockB advanceB 6 (by decide) hw6
    lowA highA low60 cut60 target previous

theorem shifted_fifty_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q58 : (Q rows base 58).take 6=[16,18,14,15,0,9])
    (cut58 : H rows base 58 6=1) (cut59 : H rows base 59 6=1) : False := by
  have before : base+58-1=base+57 := by omega
  have next57 : (base+57+1)%240=base+58 := by omega
  have next58 : (base+58+1)%240=base+59 := by omega
  have edge57 := actual_edge width rows hc (base+57)
    (phase_lt base 57 hb (by decide))
  have edge58 := actual_edge width rows hc (base+58)
    (phase_lt base 58 hb (by decide))
  rw [next57] at edge57
  rw [next58] at edge58
  have ports58 := edge_ports width (base+58) _ _ edge58
  have l58 : leftLow (base+58) (cut (base+58))≤1 := by
    simpa only [lowCarryAt_zero] using ports58.2.2.2.1 0
  have low58 : lowCarryAt (Q rows base 58)
      (leftLow (base+58) (cut (base+58))) 6=0 := by
    change (norm ((Q rows base 58).take 6)
      (leftLow (base+58) (cut (base+58)))).2=0
    rw [q58]
    exact (low_ports _ l58).2.2
  have index5 : 5<(Q rows base 58).length := by rw [ports58.1]; omega
  have value5 : (Q rows base 58).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q58
  have previous : highDigitAt (Q rows base 58) (scalarCarry (base+58)) (6-1)=0 := by
    change highDigitAt (Q rows base 58) (scalarCarry (base+58)) 5=0
    rw [highDigitAt_eq _ _ 5 index5,value5,cut58]
  have edgeA : edgeB width (base+58-1) (Q rows base 57) (Q rows base 58)=true := by
    simpa only [before] using edge57
  have clockA : clock (base+58-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+58-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+58)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+58)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 59)
      (scalarCarry ((base+58+1)%240)) 6=1 := by
    simpa only [next58] using cut59
  exact ShiftedColumnTrap.shifted_no_trap width (base+58)
    (Q rows base 57) (Q rows base 58) (Q rows base 59)
    edgeA edge58 clockA advanceA clockB advanceB 6 (by decide) hw6
    low58 cut58 target previous

structure SixtyZeroProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (r : Fin 19) (k : Fin 2) : Prop where
  width_seven : 7≤width
  rval : r.val=(Q rows base 60).getD 6 0
  kcut : k.val=H rows base 60 7
  q60six : (Q rows base 60).take 6=[11,14,10,3,14,0]
  q60seven : (Q rows base 60).take 7=[11,14,10,3,14,0,r.val]
  cut6_link : H rows base 60 6=(r.val+k.val)/10
  image61 : (Q rows base 61).take 6=
    (step 60 [11,14,10,3,14,0,r.val] k.val).take 6
  sixth61 : (Q rows base 61).getD 5 0=r.val%10+((r.val+k.val)/10)%10
  upper : (Q rows base 61).getD 5 0≤10

theorem caps_phase60_fourteen_zero_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (Q rows base 60).take 6=[11,14,10,3,14,0]) :
    ∃ r : Fin 19, ∃ k : Fin 2, SixtyZeroProfile width rows base r k := by
  have hw7 : 7≤width := by
    by_cases hw : width=6
    · have tail := caps_scalar_tail width rows hc (base+60)
        (phase_lt base 60 hb (by decide))
      change (Q rows base 60).getD (width-1) 0=scalar (base+60) at tail
      have value : (Q rows base 60).getD 5 0=0 :=
        take_value _ _ 6 5 (by decide) entry
      rw [hw] at tail
      change (Q rows base 60).getD 5 0=scalar (base+60) at tail
      rw [value] at tail
      have impossible : False := by
        rcases hb with rfl | rfl | rfl
        · change 0=8 at tail
          omega
        · change 0=14 at tail
          omega
        · change 0=2 at tail
          omega
      exact impossible.elim
    · omega
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  let r0 := (Q rows base 60).getD 6 0
  have q60wide : (Q rows base 60).take 7=[11,14,10,3,14,0,r0] := by
    rw [take_succ_getD _ 6 (by rw [ports60.1]; omega),entry]
  have rb : r0≤18 := ports60.2.2.1 r0
    (List.mem_of_mem_take (by rw [q60wide]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q60 : (Q rows base 60).take 7=[11,14,10,3,14,0,r.val] := q60wide
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (Q rows base 61).take 6=
    (step 60 ((Q rows base 60).take 7) k.val).take 6 at out60
  rw [q60] at out60
  have value61 : (Q rows base 61).getD 5 0=r.val%10+((r.val+k.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) out60).trans (zero_sixty_image _ _)
  have linked := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ q60 k kcut
  change H rows base 60 6=(r.val+k.val)/10 at linked
  have upper : (Q rows base 61).getD 5 0≤10 := by
    rw [value61]
    exact zero_sixty_upper r.val k.val
      (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ k.isLt)
  exact ⟨r,k,{
    width_seven := hw7
    rval := rfl
    kcut := kcut
    q60six := entry
    q60seven := q60
    cut6_link := linked
    image61 := out60
    sixth61 := value61
    upper := upper }⟩

theorem trace_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (a b c d : Fin 2)
    (p : Trace width rows base y a b c d) : False := by
  rcases p.selected with four | high | shifted | zero
  · exact Terminal61SixFourEightSmall.caps_phase61_six_four_eight_four_excluded
      width rows hc base hb (p.q61.trans four)
  · rcases high with ⟨c1,d1,q59,q60,q61⟩
    have source61 : (Q rows base 61).take 5=[7,6,4,8,5] := p.q61.trans q61
    obtain ⟨E,F,G,K,later⟩ :=
      Terminal61SixFourEightSmall.caps_phase61_six_four_eight_five_profile
        width rows hc base hb source61
    exact high_sixty_excluded width rows hc base hb p.width_six
      (p.q59.trans q59) (p.q60.trans q60)
      (p.ccut.symm.trans c1) (p.dcut.symm.trans d1) later.cut61_five
  · rcases shifted with ⟨b1,c1,q58,q59,q60,q61⟩
    exact shifted_fifty_eight_excluded width rows hc base hb p.width_six
      (p.q58.trans q58) (p.bcut.symm.trans b1) (p.ccut.symm.trans c1)
  · rcases zero with ⟨b1,c0,q58,q59,q60,q61⟩
    obtain ⟨r,k,bound⟩ := caps_phase60_fourteen_zero_profile
      width rows hc base hb p.width_six (p.q60.trans q60)
    have lower := Terminal61SixFourEightSmall.caps_phase61_six_four_eight_five_sixth_lower
      width rows hc base hb (p.q61.trans q61)
    have upper := bound.upper
    omega

theorem caps_phase57_seven_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,10]) : False := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase57_seven_ten_trace width rows hc base hb entry
  exact trace_excluded width rows hc base hb y a b c d p

structure RemainingProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57SevenSevenCarryRefined.RefinedProfile rows base z a b c d
  source : z.val=9 ∨ z.val=14

theorem caps_phase57_seven_seven_remaining_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 4=[8,9,7,7]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, RemainingProfile rows base z a b c d := by
  obtain ⟨z,a,b,c,d,p⟩ :=
    Terminal57SevenSevenCarryRefined.caps_phase57_seven_seven_carry_profile
      width rows hc base hb entry
  have pairs := Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ p.prior.scalar
  have source : z.val=9 ∨ z.val=14 := by
    by_cases ten : z.val=10
    · have fixed : (Q rows base 57).take 5=[8,9,7,7,10] := by
        simpa only [ten] using p.prior.q57
      exact (caps_phase57_seven_ten_excluded width rows hc base hb fixed).elim
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
      omega
  exact ⟨z,a,b,c,d,⟨p,source⟩⟩

#print axioms caps_phase57_seven_ten_trace
#print axioms high_sixty_excluded
#print axioms shifted_fifty_eight_excluded
#print axioms caps_phase60_fourteen_zero_profile
#print axioms trace_excluded
#print axioms caps_phase57_seven_ten_excluded
#print axioms caps_phase57_seven_seven_remaining_profile
end W20ScalarT240.Terminal57SevenTenClosed
