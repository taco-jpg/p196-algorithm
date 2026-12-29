import P196.W20ScalarT240.Terminal11LowSixthActual
import P196.W20ScalarT240.Terminal13LowSixZeroExcluded

namespace W20ScalarT240.Terminal13LowFifthRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def NineCover (k v a : Nat) : Prop :=
  (k=0 ∧ Terminal13LowSixZero.LowFifthCover v a) ∨
  (k=1 ∧ ((v=12 ∧ a=1) ∨ (v=13 ∧ a=0)))

private theorem fifth_of_prefix (q : List Nat) (v : Nat)
    (h : q.take 5=[8,6,6,8,v]) : q.getD 4 0=v := by
  have p := congrArg (fun r : List Nat => r.getD 4 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
    show 4<5 by decide,↓reduceIte] using p

theorem caps_phase13_nine_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    NineCover (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
      ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  have original := Terminal13LowFifth.caps_phase13_low_fifth_cover
    width rows hc base hb (by omega) k11 hentry
  rcases original with low | high
  · exact Or.inl ⟨low.1,Terminal13LowSixZero.caps_phase13_zero_fifth_refined
      width rows hc base hb hw k11 hentry low.1⟩
  · have p := Terminal11LowSixth.caps_phase13_one_fifth_refined
      width rows hc base hb hw k11 hentry high.1
    refine Or.inr ⟨high.1,?_⟩
    rcases p with twelve | thirteen
    · exact Or.inl ⟨fifth_of_prefix _ 12 twelve.1,twelve.2⟩
    · exact Or.inr ⟨fifth_of_prefix _ 13 thirteen.1,thirteen.2⟩

theorem caps_phase13_fifth_seventeen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    (rows.getD (base+13) []).getD 4 0≠17 := by
  have p := caps_phase13_nine_cover width rows hc base hb hw k11 hentry
  unfold NineCover Terminal13LowSixZero.LowFifthCover at p
  omega

theorem caps_phase13_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    (rows.getD (base+13) []).getD 4 0=1 ∨ (rows.getD (base+13) []).getD 4 0=2 ∨
    (rows.getD (base+13) []).getD 4 0=3 ∨ (rows.getD (base+13) []).getD 4 0=4 ∨
    (rows.getD (base+13) []).getD 4 0=6 ∨ (rows.getD (base+13) []).getD 4 0=7 ∨
    (rows.getD (base+13) []).getD 4 0=8 ∨ (rows.getD (base+13) []).getD 4 0=12 ∨
    (rows.getD (base+13) []).getD 4 0=13 := by
  have p := caps_phase13_nine_cover width rows hc base hb hw k11 hentry
  unfold NineCover Terminal13LowSixZero.LowFifthCover at p
  omega

#print axioms caps_phase13_nine_cover
#print axioms caps_phase13_fifth_seventeen_excluded
#print axioms caps_phase13_fifth_values
end W20ScalarT240.Terminal13LowFifthRefined
