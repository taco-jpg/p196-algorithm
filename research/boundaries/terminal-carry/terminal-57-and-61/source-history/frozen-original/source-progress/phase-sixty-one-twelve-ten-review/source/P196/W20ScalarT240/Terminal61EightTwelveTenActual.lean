import Lean
import P196.W20ScalarT240.Terminal61EightTwelveTenAlgebra
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal65SeventeenFourthActual
import P196.W20ScalarT240.Terminal55SevenFifthActual

namespace W20ScalarT240.Terminal61EightTwelveTen
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196TwelveTenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196TwelveTenEdge

elab "p196TwelveTenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196TwelveTenForward

elab "p196TwelveTenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196TwelveTenValue

elab "p196TwelveTenExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196TwelveTenExtend

elab "p196TwelveTenCut4" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_cut4)
private abbrev actual_cut4 := p196TwelveTenCut4

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 10) (a b c d : Fin 2) : Prop where
  prior61 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 12 w A B C D
  generic65 : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y z A B C D
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65SeventeenFourth.ElevenActualProfile rows base w A B C D
  xval : x.val=(Q rows base 61).getD 4 0
  acut : a.val=H rows base 61 5
  bcut : b.val=H rows base 62 5
  ccut : c.val=H rows base 63 5
  dcut : d.val=H rows base 64 5
  q61 : (Q rows base 61).take 5=[7,8,12,10,x.val]
  q62 : (Q rows base 62).take 5=row62 x.val a
  q63 : (Q rows base 63).take 5=row63 x.val a b
  q64 : (Q rows base 64).take 5=row64 x.val a b c
  q65 : (Q rows base 65).take 4=row65 x.val a b c d
  source_cut_zero : H rows base 61 4=0
  middle_cut_zero : H rows base 63 4=0
  selected : Result x.val a b c d

theorem caps_phase61_twelve_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,8,12,10]) :
    ∃ x : Fin 10, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw5 := caps_width_five width rows hc
  have entry3 : (Q rows base 61).take 3=[7,8,12] := by
    simpa using congrArg (List.take 3) entry
  obtain ⟨w,A,B,C,D,early⟩ :=
    Terminal61EightFourth.caps_phase61_eight_fourth_profile
      width rows hc base hb 12 (Or.inr rfl) entry3
  have w10 : w.val=10 := early.wval.trans (take_value _ _ 4 3 (by decide) entry)
  have selected := early.selection
  rw [w10] at selected
  have earlyPorts := ten_ports A.val C.val D.val _ selected
  have cut61zero : H rows base 61 4=0 := early.acut.symm.trans earlyPorts.1
  have sourceEntry := early.entry
  rw [w10,earlyPorts.1] at sourceEntry
  have second65 : (Q rows base 65).getD 1 0=17 := ten_second _ sourceEntry
  have thirds : (Q rows base 65).getD 2 0=11 ∨
      (Q rows base 65).getD 2 0=12 := by
    have cb := C.isLt
    have ht := earlyPorts.2
    omega
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (by omega))
  let x0 := (Q rows base 61).getD 4 0
  have raw61 : (Q rows base 61).take 5=[7,8,12,10,x0] := by
    calc
      _ = (Q rows base 61).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports61.1]; omega)
      _ = [7,8,12,10,x0] := by rw [entry]; rfl
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have rec61 := actual_cut4 width rows hc (base+61) (by omega) hw5 _ raw61 a acut
  change H rows base 61 4=(x0+a.val)/10 at rec61
  have xb : x0<10 := by rw [cut61zero] at rec61; omega
  let x : Fin 10 := ⟨x0,xb⟩
  have q61 : (Q rows base 61).take 5=[7,8,12,10,x.val] := raw61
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
  obtain ⟨y,z,E,F,G,J,generic⟩ :=
    Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have y17 : y.val=17 := generic.second65_eq.trans second65
  have zcases : z.val=11 ∨ z.val=12 := by
    rw [generic.third65_eq]
    exact thirds
  have genericSelection := generic.selection
  rw [y17] at genericSelection
  have Eone := later_first_cut z.val E.val F.val G.val _ zcases genericSelection
  have cut65one : H rows base 65 3=1 := generic.carry65_eq.symm.trans Eone
  have prefix65 : (Q rows base 65).take 3=[5,17,(Q rows base 65).getD 2 0] := by
    have p := generic.prefix65
    rw [y17,generic.third65_eq] at p
    exact p
  have elevenHistory : (Q rows base 65).getD 2 0=11 →
      ∃ v : Fin 19, ∃ K L M N : Fin 2,
        Terminal65SeventeenFourth.ElevenActualProfile rows base v K L M N := by
    intro h11
    have p : (Q rows base 65).take 3=[5,17,11] := by
      simpa only [h11] using prefix65
    exact Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_profile
      width rows hc base hb p
  have later : Later (row65 x.val a b c d) := by
    rcases thirds with h11 | h12
    · obtain ⟨v,K,L,M,N,p⟩ := elevenHistory h11
      have values := Terminal65SeventeenFourth.eleven_values _ _ _ _ p.selected
      rw [p.trace.wval,take_value _ _ 4 3 (by decide) q65] at values
      exact Or.inl ⟨(take_value _ _ 4 2 (by decide) q65).symm.trans h11,values⟩
    · have ports65 := edge_ports width (base+65) _ _
        (actual_edge width rows hc _ (by omega))
      have i3 : 3<(Q rows base 65).length := by rw [ports65.1]; omega
      have rec65 := highCarryAt_eq (Q rows base 65) (scalarCarry (base+65)) 3 i3
      have h4 := highCarryAt_le_one (Q rows base 65) (scalarCarry (base+65))
        4 ports65.2.2.1 (scalarCarry_le_one _)
      change H rows base 65 3=((Q rows base 65).getD 3 0+H rows base 65 4)/10 at rec65
      rw [cut65one] at rec65
      have lower : 9≤(Q rows base 65).getD 3 0 := by omega
      rw [take_value _ _ 4 3 (by decide) q65] at lower
      exact Or.inr ⟨(take_value _ _ 4 2 (by decide) q65).symm.trans h12,lower⟩
  have gateEntry : (x.val+a.val)/10=0 := rec61.symm.trans cut61zero
  have result := certificate x a b c d gateEntry later
  have rec63 := actual_cut4 width rows hc (base+63) (by omega) hw5 _ q63 c ccut
  have cut63zero : H rows base 63 4=0 := rec63.trans result.2.1
  have third65eleven : (Q rows base 65).getD 2 0=11 := by
    have val := take_value _ _ 4 2 (by decide) q65
    rcases result.2.2 with p | p
    · simpa only [p] using val
    · simpa only [p] using val
  exact ⟨x,a,b,c,d,{
    prior61 := ⟨w,A,B,C,D,early⟩
    generic65 := ⟨y,z,E,F,G,J,generic⟩
    later65 := elevenHistory third65eleven
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    source_cut_zero := cut61zero
    middle_cut_zero := cut63zero
    selected := result }⟩

theorem caps_phase61_twelve_ten_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,8,12,10]) :
    (Q rows base 61).getD 4 0∈[1,3,5,7,8] ∧
    H rows base 61 4=0 ∧ H rows base 63 4=0 ∧
    ((Q rows base 65).take 4=[5,17,11,12] ∨
      (Q rows base 65).take 4=[5,17,11,13]) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase61_twelve_ten_profile width rows hc base hb entry
  have values := selected_values _ _ _ p.selected.1
  rw [p.xval] at values
  refine ⟨values,p.source_cut_zero,p.middle_cut_zero,?_⟩
  rcases p.selected.2.2 with h | h
  · exact Or.inl (p.q65.trans h)
  · exact Or.inr (p.q65.trans h)

#print axioms caps_phase61_twelve_ten_profile
#print axioms caps_phase61_twelve_ten_ports
end W20ScalarT240.Terminal61EightTwelveTen
