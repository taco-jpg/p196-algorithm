import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Literal public exposure of the existing one_eleven_scalar from exact donor7ce0. Only private visibility and namespace change; its complete Nat domain and proof remain unchanged. The normalized growing equation also covers offset ten after cancellation of a supplied base. No new classifier or native execution. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar

theorem one_eleven_scalar (v b bn n h o : Nat)
    (hv : v≤18) (hb : b≤1) (hbn : bn≤1)
    (hBackLow : 10*b≤v+bn) (_hBackHigh : v+bn≤10*b+9)
    (hGrow : 11+10*n=v+1+b) (hColumn : o+10*n=v+h)
    (hOutput : o≤9) :
    h=0 ∧ v=9 ∧ n=0 ∧ b=1 ∧ bn=1 := by
  have hn : n=0 := by omega
  have hvLower : 9≤v := by omega
  have hvUpper : v≤9 := by omega
  exact ⟨by omega,by omega,hn,by omega,by omega⟩

#print axioms one_eleven_scalar
end P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar
