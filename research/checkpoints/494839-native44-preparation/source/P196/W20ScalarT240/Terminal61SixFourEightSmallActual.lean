import Lean
import P196.W20ScalarT240.Terminal61SixFourEightSmallAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal65ThirteenSixFourthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal61SixFourEightSmall
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SixFourEightSmallEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196SixFourEightSmallEdge
elab "p196SixFourEightSmallPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.phase_lt)
private abbrev phase_lt := p196SixFourEightSmallPhase
elab "p196SixFourEightSmallForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_forward)
private abbrev actual_forward := p196SixFourEightSmallForward
elab "p196SixFourEightSmallValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196SixFourEightSmallValue
elab "p196SixFourEightSmallTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196SixFourEightSmallTakeSucc
elab "p196SixFourEightSmallCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196SixFourEightSmallCut

structure Trace (width : Nat) (rows : List (List Nat)) (base x : Nat)
    (a b c d : Fin 2) : Prop where
  prior61 : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base r A B C D
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenSixFourth.ActualProfile rows base w A B C D
  width_five : 5≤width
  q61 : (Q rows base 61).take 5=[7,6,4,8,x]
  q62 : (Q rows base 62).take 5=row62 x a
  q63 : (Q rows base 63).take 5=row63 x a b
  q64 : (Q rows base 64).take 5=row64 x a b c
  q65 : (Q rows base 65).take 4=row65 x a b c d
  q65three : (Q rows base 65).take 3=[5,13,6]
  acut : a.val=H rows base 61 5
  bcut : b.val=H rows base 62 5
  ccut : c.val=H rows base 63 5
  dcut : d.val=H rows base 64 5
  cut61_four : H rows base 61 4=0
  cut63_four : H rows base 63 4=1
  middle : ((row63 x a b).getD 4 0+c.val)/10=1

theorem caps_phase61_six_four_eight_small_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Nat) (hx : x≤6)
    (entry : (Q rows base 61).take 5=[7,6,4,8,x]) :
    ∃ a b c d : Fin 2, Trace width rows base x a b c d := by
  have hw5 := caps_width_five width rows hc
  have entry3 : (Q rows base 61).take 3=[7,6,4] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨r,A,B,C,D,old⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile
      width rows hc base hb entry3
  have r8 : r.val=8 := old.rval.trans (take_value _ _ 5 3 (by decide) entry)
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have source := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw5 _ entry a acut
  change H rows base 61 4=(x+a.val)/10 at source
  have cut61 : H rows base 61 4=0 := by
    have ab := a.isLt
    omega
  have A0 : A.val=0 := old.acut.trans cut61
  have selected := profile_eight_low_rows _ _ _ _ _ _ _ _ old.scalar r8 A0
  have cut63 : H rows base 63 4=1 := old.ccut.symm.trans selected.1
  have q62 : (Q rows base 62).take 5=row62 x a := by
    change (Q rows base 62).take 5=
      (step 61 ((Q rows base 61).take 5) a.val).take 5 at out61
    simpa only [entry,row62] using out61
  have q63 : (Q rows base 63).take 5=row63 x a b := by
    change (Q rows base 63).take 5=
      (step 62 ((Q rows base 62).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  have q64 : (Q rows base 64).take 5=row64 x a b c := by
    change (Q rows base 64).take 5=
      (step 63 ((Q rows base 63).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  have q65 : (Q rows base 65).take 4=row65 x a b c d := by
    change (Q rows base 65).take 4=
      (step 64 ((Q rows base 64).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have q65three : (Q rows base 65).take 3=[5,13,6] :=
    old.q65.trans selected.2.2.2.2
  obtain ⟨w,A65,B66,C67,D68,later⟩ :=
    Terminal65ThirteenSixFourth.caps_phase65_thirteen_six_fourth_profile
      width rows hc base hb q65three
  have middle := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 4 hw5 _ q63 c ccut
  change H rows base 63 4=((row63 x a b).getD 4 0+c.val)/10 at middle
  rw [cut63] at middle
  exact ⟨a,b,c,d,{
    prior61 := ⟨r,A,B,C,D,old⟩
    later65 := ⟨w,A65,B66,C67,D68,later⟩
    width_five := hw5
    q61 := entry
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    q65three := q65three
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut61_four := cut61
    cut63_four := cut63
    middle := middle.symm }⟩

theorem caps_phase61_six_four_eight_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 5=[7,6,4,8,4]) : False := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase61_six_four_eight_small_trace
    width rows hc base hb 4 (by decide) entry
  obtain ⟨w,A,B,C,D,later⟩ := p.later65
  have good := Terminal65ThirteenSixFourth.profile_values
    _ _ _ _ _ _ _ _ _ later.selected
  have actualGood : (Q rows base 65).getD 3 0∈[2,3,4,7,8] := by
    simpa only [later.trace.wval] using good
  have bad := four_output a b c d p.middle
  have value : (Q rows base 65).getD 3 0=(row65 4 a b c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) p.q65
  rw [←value] at bad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at actualGood bad
  omega

structure FiveProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (a b c d : Fin 2) : Prop where
  trace : Trace width rows base 5 a b c d
  a_one : a.val=1
  c_one : c.val=1
  q62 : (Q rows base 62).take 5=[15,12,8,16,11]
  q63 : (Q rows base 63).take 5=[7,9,11,15,9]
  q64 : (Q rows base 64).take 5=[15,9,3,12,0]
  q65 : (Q rows base 65).take 4=[5,13,6,3]
  cut61_five : H rows base 61 5=1
  cut63_five : H rows base 63 5=1

theorem caps_phase61_six_four_eight_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 5=[7,6,4,8,5]) :
    ∃ a b c d : Fin 2, FiveProfile width rows base a b c d := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase61_six_four_eight_small_trace
    width rows hc base hb 5 (by decide) entry
  have fields := five_fields a b c d p.middle
  exact ⟨a,b,c,d,{
    trace := p
    a_one := fields.1
    c_one := fields.2.1
    q62 := p.q62.trans fields.2.2.1
    q63 := p.q63.trans fields.2.2.2.1
    q64 := p.q64.trans fields.2.2.2.2.1
    q65 := p.q65.trans fields.2.2.2.2.2
    cut61_five := p.acut.symm.trans fields.1
    cut63_five := p.ccut.symm.trans fields.2.1 }⟩

structure SixthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (e f g : Fin 2) : Prop where
  prior : ∃ a b c d : Fin 2, FiveProfile width rows base a b c d
  width_six : 6≤width
  yval : y.val=(Q rows base 61).getD 5 0
  ecut : e.val=H rows base 61 6
  fcut : f.val=H rows base 62 6
  gcut : g.val=H rows base 63 6
  q61 : (Q rows base 61).take 6=[7,6,4,8,5,y.val]
  q62 : (Q rows base 62).take 6=[15,12,8,16,11,next62 y.val e.val]
  q63 : (Q rows base 63).take 6=[7,9,11,15,9,next63 (next62 y.val e.val) f.val]
  first : (y.val+e.val)/10=1
  last : (next63 (next62 y.val e.val) f.val+g.val)/10=1
  lower : 11≤y.val

theorem caps_phase61_six_four_eight_five_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 5=[7,6,4,8,5]) :
    ∃ y : Fin 19, ∃ e f g : Fin 2, SixthProfile width rows base y e f g := by
  obtain ⟨a,b,c,d,old⟩ := caps_phase61_six_four_eight_five_profile
    width rows hc base hb entry
  have hw5 := old.trace.width_five
  have hw6 : 6≤width := by
    by_cases hw : width=5
    · have tail := caps_scalar_tail width rows hc (base+61)
        (phase_lt base 61 hb (by decide))
      change (Q rows base 61).getD (width-1) 0=scalar (base+61) at tail
      have value : (Q rows base 61).getD 4 0=5 :=
        take_value _ _ 5 4 (by decide) entry
      rw [hw] at tail
      change (Q rows base 61).getD 4 0=scalar (base+61) at tail
      rw [value] at tail
      have impossible : False := by
        rcases hb with rfl | rfl | rfl
        · change 5=16 at tail
          omega
        · change 5=10 at tail
          omega
        · change 5=4 at tail
          omega
      exact impossible.elim
    · omega
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc _ (phase_lt base 62 hb (by decide)))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  let y0 := (Q rows base 61).getD 5 0
  have q61wide : (Q rows base 61).take 6=[7,6,4,8,5,y0] := by
    rw [take_succ_getD _ 5 (by rw [ports61.1]; omega),entry]
    rfl
  have yb : y0≤18 := ports61.2.2.1 y0
    (List.mem_of_mem_take (by rw [q61wide]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q61 : (Q rows base 61).take 6=[7,6,4,8,5,y.val] := q61wide
  obtain ⟨e,ecut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨f,fcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨g,gcut,_⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  change (Q rows base 62).take 6=
    (step 61 ((Q rows base 61).take 6) e.val).take 6 at out61
  rw [q61] at out61
  have value62 : (Q rows base 62).getD 5 0=next62 y.val e.val :=
    (take_value _ _ 6 5 (by decide) out61).trans (sixth62_image _ _)
  have q62 : (Q rows base 62).take 6=[15,12,8,16,11,next62 y.val e.val] := by
    rw [take_succ_getD _ 5 (by rw [ports62.1]; omega),old.q62,value62]
    rfl
  change (Q rows base 63).take 6=
    (step 62 ((Q rows base 62).take 6) f.val).take 6 at out62
  rw [q62] at out62
  have value63 : (Q rows base 63).getD 5 0=next63 (next62 y.val e.val) f.val :=
    (take_value _ _ 6 5 (by decide) out62).trans (sixth63_image _ _)
  have q63 : (Q rows base 63).take 6=
      [7,9,11,15,9,next63 (next62 y.val e.val) f.val] := by
    rw [take_succ_getD _ 5 (by rw [ports63.1]; omega),old.q63,value63]
    rfl
  have first := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ q61 e ecut
  change H rows base 61 5=(y.val+e.val)/10 at first
  rw [old.cut61_five] at first
  have last := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 g gcut
  change H rows base 63 5=(next63 (next62 y.val e.val) f.val+g.val)/10 at last
  rw [old.cut63_five] at last
  have lower := sixth_lower y.val e.val f.val g.val
    (Nat.le_of_lt_succ y.isLt) (Nat.le_of_lt_succ e.isLt)
    (Nat.le_of_lt_succ f.isLt) (Nat.le_of_lt_succ g.isLt) first.symm last.symm
  exact ⟨y,e,f,g,{
    prior := ⟨a,b,c,d,old⟩
    width_six := hw6
    yval := rfl
    ecut := ecut
    fcut := fcut
    gcut := gcut
    q61 := q61
    q62 := q62
    q63 := q63
    first := first.symm
    last := last.symm
    lower := lower }⟩

theorem caps_phase61_six_four_eight_five_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 5=[7,6,4,8,5]) :
    11≤(Q rows base 61).getD 5 0 := by
  obtain ⟨y,e,f,g,p⟩ := caps_phase61_six_four_eight_five_sixth_profile
    width rows hc base hb entry
  simpa only [p.yval] using p.lower

#print axioms caps_phase61_six_four_eight_small_trace
#print axioms caps_phase61_six_four_eight_four_excluded
#print axioms caps_phase61_six_four_eight_five_profile
#print axioms caps_phase61_six_four_eight_five_sixth_profile
#print axioms caps_phase61_six_four_eight_five_sixth_lower
end W20ScalarT240.Terminal61SixFourEightSmall
