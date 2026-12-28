import P196.W20ScalarT240.Terminal76FifthThreeDirect
import P196.W20ScalarT240.Terminal76FifthThreeReturnAlgebra

/-! Correlated actual next-base fifth profile, using the complete existing late trace. -/
namespace W20ScalarT240.Terminal76FifthThreeReturn
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase76_12043_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (w : Nat)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,3,w]) :
    ∃ x : Nat, x≤8 ∧
      ThreeReturnProfile w
        (highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6)
        (highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5)
        (highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5) x ∧
      (rows.getD ((base+80)%240) []).take 5=[17,3,6,10,x] := by
  obtain ⟨a,b,c,e,t,u,v,ea,eb,ec,ee,ab,bb,cb,ebd,
    wb,tb,ub,vb,et,qt,eu,ev,qv,q77,q78,q79,qnext⟩ :=
    Terminal76FifthThreeDirect.caps_phase76_12043_late_profile
      width rows hc base hb hw w hentry
  have cover := Terminal73FifteenSixthOne.three_late_sixth
    w a b c e t u v wb ab bb cb ebd et qt eu ev qv
  let x := (v+1)%10+(v+e)%10
  have ar := three_return_profile w a b c e t u v x
    cover ab bb cb ebd et eu ev qv.symm rfl
  have xr : (rows.getD ((base+80)%240) []).take 5=[17,3,6,10,x] := by
    rw [qnext,three_step79 v e ar.1 ebd qv.symm]
  refine ⟨x,three_return_fifth_bound w a b e x bb ebd ar.2,?_,xr⟩
  simpa only [ea,eb,ee] using ar.2

#print axioms caps_phase76_12043_return_profile
end W20ScalarT240.Terminal76FifthThreeReturn
