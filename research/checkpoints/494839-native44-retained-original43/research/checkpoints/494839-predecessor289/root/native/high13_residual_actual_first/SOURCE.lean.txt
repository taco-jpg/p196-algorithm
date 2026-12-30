import P196.W20ScalarT240.Terminal13HighResidualAlgebra
import P196.W20ScalarT240.Terminal13HighTwoFifths
import P196.W20ScalarT240.Terminal13HighEarlySixth

namespace W20ScalarT240.Terminal13HighResidual
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure ActualProfile (rows : List (List Nat)) (base x y a b c d e f : Nat) : Prop where
  original : Terminal13TwelveSixth.ActualProfile rows base x y a b c d e f
  inverse : Terminal13HighEarlyFourInverse.FourInverse x a b c
  late : Terminal17ElevenHighFifth.ActualProfile rows base
  selected : SourceProfile x a b c ((rows.getD (base+17) []).getD 4 0)

theorem caps_low11_high13_residual_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base x.val y.val a.val b.val c.val d.val e.val f.val := by
  have old := Terminal13HighTwoFifths.caps_low11_high13_two_fifths_profile
    width rows hc base hb k11 hentry h13one
  obtain ⟨x,y,a,b,c,d,e,f,p,inv⟩ := old.early
  have cover : x.val=12 ∨ x.val=13 ∨ x.val=14 ∨
      x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    simpa only [p.xval] using
      Terminal13HighEarlySixth.caps_low11_high13_sixth_refined_cover
        width rows hc base hb k11 hentry h13one
  have at14 := (Terminal13TwelveSixth.sixth_selection x.val a.val b.val c.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ a.isLt)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt) p.gate13 p.gate15).2.2.2.2.1
  have value17 : (rows.getD (base+17) []).getD 4 0=
      Terminal13TwelveSixth.fifth17 x.val a.val b.val c.val d.val :=
    take_value _ _ 5 4 (by decide) p.q17five
  have late : Terminal13TwelveSixth.fifth17 x.val a.val b.val c.val d.val=10 ∨
      Terminal13TwelveSixth.fifth17 x.val a.val b.val c.val d.val=15 := by
    rw [←value17]
    exact old.fifth
  have selected := residual_projection x.val a b c d cover at14
    inv.1 inv.2.1 inv.2.2 late
  refine ⟨x,y,a,b,c,d,e,f,{
    original := p
    inverse := inv
    late := old.late
    selected := ?_
  }⟩
  rw [value17]
  exact selected

theorem caps_low11_high13_residual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    SourceProfile ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6)
      ((rows.getD (base+17) []).getD 4 0) := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_low11_high13_residual_profile width rows hc base hb k11 hentry h13one
  rw [←p.original.xval,←p.original.acut,←p.original.bcut,←p.original.ccut]
  exact p.selected

theorem caps_low11_high13_fifteen_sources
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ((rows.getD (base+13) []).getD 5 0=13 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0) ∨
    ((rows.getD (base+13) []).getD 5 0=18 ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0) := by
  exact source_fifteen _ _ _ _ _
    (caps_low11_high13_residual width rows hc base hb k11 hentry h13one) hv

theorem caps_low11_high13_fifteen_early_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=0 ∧
    (rows.getD (base+15) []).take 6=[8,11,6,11,13,13] ∧
    (rows.getD (base+16) []).take 6=[17,2,14,3,8,7] := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_low11_high13_residual_profile width rows hc base hb k11 hentry h13one
  have source15 := source_fifteen _ _ _ _ _ p.selected hv
  have images := fifteen_images x.val a b c d source15
  refine ⟨p.original.ccut.symm.trans images.1,?_,?_⟩
  · simpa only [images.2.1] using p.original.q15six
  · simpa only [images.2.2.1] using p.original.q16six

#print axioms caps_low11_high13_residual_profile
#print axioms caps_low11_high13_residual
#print axioms caps_low11_high13_fifteen_sources
#print axioms caps_low11_high13_fifteen_early_rows
end W20ScalarT240.Terminal13HighResidual
