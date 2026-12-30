import P196.W20ScalarT240.Terminal13TwelveConditionalInverse
import P196.W20ScalarT240.Terminal13TwelveSixthActual

namespace W20ScalarT240.Terminal13TwelveConditional
open ColumnNormalization Terminal13TwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fifth_of_profile
    (rows : List (List Nat)) (base x y a b c d e f : Nat)
    (p : ActualProfile rows base x y a b c d e f) :
    (rows.getD (base+17) []).getD 4 0=fifth17 x a b c d := by
  have cell : ((rows.getD (base+17) []).take 5).getD 4 0=fifth17 x a b c d :=
    congrArg (fun q : List Nat => q.getD 4 0) p.q17five
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
    show 4<5 from by decide,↓reduceIte] using cell

/-- Conditional only: the five-value phase17 inlet is an explicit premise.
The complete actual suffix identities are retained in ActualProfile. -/
theorem caps_low11_high13_conditional_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (late : FiveValues ((rows.getD (base+17) []).getD 4 0)) :
    ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base x.val y.val a.val b.val c.val d.val e.val f.val ∧
      EarlyInverse x.val a.val b.val c.val := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have cell := fifth_of_profile rows base x.val y.val a.val b.val c.val d.val e.val f.val p
  have scalar_late : FiveValues (fifth17 x.val a.val b.val c.val d.val) := by
    rw [←cell]
    exact late
  exact ⟨x,y,a,b,c,d,e,f,p,
    conditional_early_inverse x.val a b c d p.gate13 p.gate15 scalar_late⟩

theorem caps_low11_high13_conditional_inverse
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (late : FiveValues ((rows.getD (base+17) []).getD 4 0)) :
    EarlyInverse
      ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6) := by
  obtain ⟨x,y,a,b,c,d,e,f,p,result⟩ :=
    caps_low11_high13_conditional_early_profile width rows hc base hb k11 hentry h13one late
  simpa only [p.xval,p.acut,p.bcut,p.ccut] using result

#print axioms caps_low11_high13_conditional_early_profile
#print axioms caps_low11_high13_conditional_inverse
end W20ScalarT240.Terminal13TwelveConditional
