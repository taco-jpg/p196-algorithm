import P196.W20ScalarT240.Terminal13FifteenSourceAlgebra
import P196.W20ScalarT240.Terminal13FifteenSeventhActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal13FifteenSource
open ExceptionalPrefix ColumnNormalization Terminal13FifteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure RefinedProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) : Prop where
  prior : Terminal13FifteenSeventh.ActualProfile rows base i y e b c d
  selected : SourceSelection
    ((rows.getD (base+13) []).getD 5 0)
    ((rows.getD (base+13) []).getD 6 0)
    (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)
    (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)
    ((rows.getD (base+15) []).getD 6 0)
    (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
    ((rows.getD (base+16) []).getD 6 0)
    ((rows.getD (base+17) []).getD 5 0)

theorem caps_low11_high13_fifteen_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    ∃ i : Fin 2, ∃ y : Fin 19, ∃ e b c d : Fin 2,
      RefinedProfile rows base i y e b c d := by
  obtain ⟨i,y,e,b,c,d,p⟩ :=
    caps_low11_high13_fifteen_seventh_profile width rows hc base hb k11 hentry h13one hv
  have value15 : (rows.getD (base+15) []).getD 6 0=(row15 i y e b).getD 6 0 :=
    take_value (rows.getD (base+15) []) (row15 i y e b) 7 6 (by decide) p.q15
  have late : LateSelection ((row15 i y e b).getD 6 0)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
      ((rows.getD (base+16) []).getD 6 0) ((rows.getD (base+17) []).getD 5 0) := by
    simpa only [value15] using p.selected
  have selected := source_selection i y e b _ _ _ p.gate13 late
  refine ⟨i,y,e,b,c,d,{ prior := p, selected := ?_ }⟩
  simpa only [p.source,p.yval,p.ecut,p.bcut,value15] using selected

theorem caps_low11_high13_fifteen_source_cases
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) :
    SourceSelection
      ((rows.getD (base+13) []).getD 5 0)
      ((rows.getD (base+13) []).getD 6 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7)
      ((rows.getD (base+15) []).getD 6 0)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7)
      ((rows.getD (base+16) []).getD 6 0)
      ((rows.getD (base+17) []).getD 5 0) := by
  obtain ⟨i,y,e,b,c,d,p⟩ :=
    caps_low11_high13_fifteen_source_profile width rows hc base hb k11 hentry h13one hv
  exact p.selected

theorem caps_low11_high13_fifteen_source_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+13) []).getD 5 0=13) :
    (rows.getD (base+13) []).getD 6 0=9 ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=1 ∧
    (rows.getD (base+15) []).getD 6 0=8 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=0 ∧
    (rows.getD (base+16) []).getD 6 0=17 ∧
    (rows.getD (base+17) []).getD 5 0=15 := by
  exact source_thirteen _ _ _ _ _ _ _ _
    (caps_low11_high13_fifteen_source_cases width rows hc base hb k11 hentry h13one hv) hx

theorem caps_low11_high13_fifteen_source_eighteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (hx : (rows.getD (base+13) []).getD 5 0=18) :
    ((rows.getD (base+13) []).getD 6 0=4 ∨ (rows.getD (base+13) []).getD 6 0=9) ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 7=0 ∧
    (rows.getD (base+15) []).getD 6 0=
      7+highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=
      1-highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 ∧
    (rows.getD (base+16) []).getD 6 0=
      16+highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 ∧
    (rows.getD (base+17) []).getD 5 0=
      14+highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 7 := by
  exact source_eighteen _ _ _ _ _ _ _ _
    (caps_low11_high13_fifteen_source_cases width rows hc base hb k11 hentry h13one hv) hx

private theorem scalar_sixteen_ne_sixteen_seventeen
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+16)≠16 ∧ scalar (base+16)≠17 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem phase_sixteen_lt (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+16<240 := by omega

private theorem width_seven_of_not_eight (width : Nat)
    (lower : 7≤width) (upper : ¬8≤width) : width=7 := by omega

theorem caps_low11_high13_fifteen_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15) : 8≤width := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  by_cases hw8 : 8≤width
  · exact hw8
  · have eq7 := width_seven_of_not_eight width hw7 hw8
    subst width
    obtain ⟨i,y,e,b,c,d,p⟩ :=
      caps_low11_high13_fifteen_seventh_profile 7 rows hc base hb k11 hentry h13one hv
    have tail16 := caps_scalar_tail 7 rows hc (base+16) (phase_sixteen_lt base hb)
    change (rows.getD (base+16) []).getD 6 0=scalar (base+16) at tail16
    have impossible := scalar_sixteen_ne_sixteen_seventeen base hb
    rcases p.selected with h | h
    · exact False.elim (impossible.1 (tail16.symm.trans h.2.2.1))
    · exact False.elim (impossible.2 (tail16.symm.trans h.2.2.1))

#print axioms caps_low11_high13_fifteen_source_profile
#print axioms caps_low11_high13_fifteen_source_cases
#print axioms caps_low11_high13_fifteen_source_thirteen
#print axioms caps_low11_high13_fifteen_source_eighteen
#print axioms caps_low11_high13_fifteen_width_eight
end W20ScalarT240.Terminal13FifteenSource
