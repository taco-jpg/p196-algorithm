import Lean
import P196.W20ScalarT240.Terminal57SevenFourteenBoundedAlgebra
import P196.W20ScalarT240.Terminal61SixFourSixFifthPorts
import P196.W20ScalarT240.Terminal57SevenSevenCarryRefinedActual

namespace W20ScalarT240.Terminal57SevenFourteenBounded
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SevenFourteenBoundedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196SevenFourteenBoundedEdge
elab "p196SevenFourteenBoundedPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.phase_lt)
private abbrev phase_lt := p196SevenFourteenBoundedPhase
elab "p196SevenFourteenBoundedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_forward)
private abbrev actual_forward := p196SevenFourteenBoundedForward
elab "p196SevenFourteenBoundedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196SevenFourteenBoundedValue
elab "p196SevenFourteenBoundedTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196SevenFourteenBoundedTakeSucc
elab "p196SevenFourteenBoundedCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196SevenFourteenBoundedCut

structure Trace (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal57SevenSevenCarryRefined.RefinedProfile rows base z A B C D
  future61 : ∃ x : Fin 19, ∃ A B C D E : Fin 2,
    Terminal61SixFourSixFifthPorts.RefinedProfile rows base x A B C D E
  width_six : 6≤width
  yval : y.val=(Q rows base 57).getD 5 0
  q57 : (Q rows base 57).take 6=[8,9,7,7,14,y.val]
  q58 : (Q rows base 58).take 6=row58 y.val a
  q59 : (Q rows base 59).take 6=row59 y.val a b
  q60 : (Q rows base 60).take 6=row60 y.val a b c
  q61 : (Q rows base 61).take 5=row61 y.val a b c d
  q61four : (Q rows base 61).take 4=[7,6,4,6]
  acut : a.val=H rows base 57 6
  bcut : b.val=H rows base 58 6
  ccut : c.val=H rows base 59 6
  dcut : d.val=H rows base 60 6
  cut57_five : H rows base 57 5=1
  cut58_five : H rows base 58 5=0
  cut59_five : H rows base 59 5=1
  first : (y.val+a.val)/10=1
  second : ((row58 y.val a).getD 5 0+b.val)/10=0
  third : ((row59 y.val a b).getD 5 0+c.val)/10=1
  initial_range : 9≤y.val ∧ y.val≤14

theorem caps_phase57_seven_fourteen_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,14]) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, Trace width rows base y a b c d := by
  have entry4 : (Q rows base 57).take 4=[8,9,7,7] := by
    simpa only [List.take_take] using congrArg (List.take 4) entry
  have hw6 := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_width_six
    width rows hc base hb entry4
  obtain ⟨z,A,B,C,D,old⟩ :=
    Terminal57SevenSevenCarryRefined.caps_phase57_seven_seven_carry_profile
      width rows hc base hb entry4
  have z14 : z.val=14 := old.prior.zval.trans
    (take_value _ _ 5 4 (by decide) entry)
  have pairs := Terminal57SevenFourthFifth.profile_pairs _ _ _ _ _ _ _ _ old.prior.scalar
  have A1 : A.val=1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
    omega
  have future := old.fourteen_future z14
  have cut57 : H rows base 57 5=1 := old.prior.acut.symm.trans A1
  have cut58 : H rows base 58 5=0 := old.prior.bcut.symm.trans future.1
  have cut59 : H rows base 59 5=1 := old.prior.ccut.symm.trans future.2.1
  have q61four : (Q rows base 61).take 4=[7,6,4,6] := future.2.2.2.2.2.1
  have later := Terminal61SixFourSixFifthPorts.caps_phase61_six_four_six_fifth_refined_profile
    width rows hc base hb q61four
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let y0 := (Q rows base 57).getD 5 0
  have q57wide : (Q rows base 57).take 6=[8,9,7,7,14,y0] := by
    rw [take_succ_getD _ 5 (by rw [ports57.1]; omega),entry]
  have yb : y0≤18 := ports57.2.2.1 y0
    (List.mem_of_mem_take (by rw [q57wide]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q57 : (Q rows base 57).take 6=[8,9,7,7,14,y.val] := q57wide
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
  have second := actual_cut width rows hc (base+58)
    (phase_lt base 58 hb (by decide)) 5 hw6 _ q58 b bcut
  rw [cut58] at second
  have third := actual_cut width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) 5 hw6 _ q59 c ccut
  rw [cut59] at third
  have secondScalar : ((y.val+1)%10+(y.val+a.val)%10+b.val)/10=0 := by
    simpa only [sixth58_image] using second.symm
  have bounds := source_range y.val a.val b.val (Nat.le_of_lt_succ y.isLt)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) first.symm secondScalar
  exact ⟨y,a,b,c,d,{
    prior := ⟨z,A,B,C,D,old⟩
    future61 := later
    width_six := hw6
    yval := rfl
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    q61four := q61four
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut57_five := cut57
    cut58_five := cut58
    cut59_five := cut59
    first := first.symm
    second := second.symm
    third := third.symm
    initial_range := bounds }⟩

theorem trace_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (a b c d : Fin 2)
    (p : Trace width rows base y a b c d) (hy : y.val=14) : False := by
  have fields := fourteen_fields a b c d
    (by simpa only [hy] using p.second) (by simpa only [hy] using p.third)
  have small := Terminal61SixFourSixFifth.caps_phase61_six_four_six_small_fifth_excluded
    width rows hc base hb p.q61four
  have q61same : (Q rows base 61).take 5=row61 14 a b c d := by
    simpa only [hy] using p.q61
  rcases fields with ⟨_,_,_,_,_,_,h2 | h3⟩
  · have value := take_value _ _ 5 4 (by decide) (q61same.trans h2)
    change (Q rows base 61).getD 4 0=2 at value
    exact small.1 value
  · have value := take_value _ _ 5 4 (by decide) (q61same.trans h3)
    change (Q rows base 61).getD 4 0=3 at value
    exact small.2 value

structure BoundedProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  trace : Trace width rows base y a b c d
  bounds : 9≤y.val ∧ y.val≤13
  nine_future : y.val=9 →
    H rows base 57 6=1 ∧ H rows base 59 6=1 ∧
    (Q rows base 58).take 6=[16,18,14,15,9,0] ∧
    (Q rows base 59).take 6=[15,16,14,11,5,10] ∧
    (Q rows base 60).take 6=[11,14,10,3,12,1] ∧
    (Q rows base 61).take 5=[7,6,4,6,4] ∧ H rows base 61 5=0

theorem refine_trace
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (y : Fin 19) (a b c d : Fin 2)
    (p : Trace width rows base y a b c d) :
    BoundedProfile width rows base y a b c d := by
  have not14 : y.val≠14 := trace_fourteen_excluded width rows hc base hb y a b c d p
  have bounds : 9≤y.val ∧ y.val≤13 := by
    have old := p.initial_range
    omega
  have nine : y.val=9 →
      H rows base 57 6=1 ∧ H rows base 59 6=1 ∧
      (Q rows base 58).take 6=[16,18,14,15,9,0] ∧
      (Q rows base 59).take 6=[15,16,14,11,5,10] ∧
      (Q rows base 60).take 6=[11,14,10,3,12,1] ∧
      (Q rows base 61).take 5=[7,6,4,6,4] ∧ H rows base 61 5=0 := by
    intro hy
    have q58same : (Q rows base 58).take 6=row58 9 a := by simpa only [hy] using p.q58
    have q59same : (Q rows base 59).take 6=row59 9 a b := by simpa only [hy] using p.q59
    have q60same : (Q rows base 60).take 6=row60 9 a b c := by simpa only [hy] using p.q60
    have q61same : (Q rows base 61).take 5=row61 9 a b c d := by simpa only [hy] using p.q61
    have not3 : (row61 9 a b c d).getD 4 0≠3 := by
      intro bad
      have small := Terminal61SixFourSixFifth.caps_phase61_six_four_six_small_fifth_excluded
        width rows hc base hb p.q61four
      exact small.2 ((take_value _ _ 5 4 (by decide) q61same).trans bad)
    have fields := nine_fields a b c d (by simpa only [hy] using p.first) not3
    rcases fields with ⟨a1,c1,q58,q59,q60,q61⟩
    have actual61 : (Q rows base 61).take 5=[7,6,4,6,4] := q61same.trans q61
    have val61 : (Q rows base 61).getD 4 0=4 :=
      take_value _ _ 5 4 (by decide) actual61
    have cut61 := Terminal61SixFourSixFifthPorts.caps_phase61_six_four_six_fifth_four_five_cut_zero
      width rows hc base hb p.q61four (Or.inl val61)
    exact ⟨p.acut.symm.trans a1,p.ccut.symm.trans c1,
      q58same.trans q58,q59same.trans q59,q60same.trans q60,actual61,cut61⟩
  exact { trace := p, bounds := bounds, nine_future := nine }

theorem caps_phase57_seven_fourteen_bounded_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,14]) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, BoundedProfile width rows base y a b c d := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase57_seven_fourteen_trace width rows hc base hb entry
  exact ⟨y,a,b,c,d,refine_trace width rows hc base hb y a b c d p⟩

theorem caps_phase57_seven_fourteen_sixth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 5=[8,9,7,7,14]) :
    9≤(Q rows base 57).getD 5 0 ∧ (Q rows base 57).getD 5 0≤13 := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase57_seven_fourteen_bounded_profile width rows hc base hb entry
  simpa only [p.trace.yval] using p.bounds

theorem caps_phase57_seven_fourteen_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 57).take 6=[8,9,7,7,14,14]) : False := by
  have entry5 : (Q rows base 57).take 5=[8,9,7,7,14] := by
    simpa only [List.take_take] using congrArg (List.take 5) entry
  have bounds := caps_phase57_seven_fourteen_sixth_bounds width rows hc base hb entry5
  have value : (Q rows base 57).getD 5 0=14 :=
    take_value _ _ 6 5 (by decide) entry
  omega

#print axioms caps_phase57_seven_fourteen_trace
#print axioms trace_fourteen_excluded
#print axioms refine_trace
#print axioms caps_phase57_seven_fourteen_bounded_profile
#print axioms caps_phase57_seven_fourteen_sixth_bounds
#print axioms caps_phase57_seven_fourteen_fourteen_excluded
end W20ScalarT240.Terminal57SevenFourteenBounded
