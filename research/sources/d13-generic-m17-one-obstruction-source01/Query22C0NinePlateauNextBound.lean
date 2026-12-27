import P196.UniformSixRelaxationProbe.Query22C0TwelveDepthTwelve

/-! A shared same-array upper bound for an adjacent depth-eleven nine plateau.
The numerical proof block is copied exactly from the previously reviewed
M15 nine-corner proof. Both low equations and the even depth-eleven update
are explicit; no selected row-twelve mode or physical premise is required. -/
namespace UniformSixRelaxationProbe.Query22C0NinePlateauNextBound
open Query22ThirdObservedLapTenthRules Query22C0TwelveDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- Preserve both actual next-column bounds and the upper next-row port. -/
theorem nine_plateau_next_bound {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (twelfth : TwelfthBoundary A L H)
    (ports : A 19 11=9 ∧ L 19 11=1 ∧ H 19 11=0 ∧
      A 20 11=9 ∧ L 20 11=1 ∧ H 20 11=1) :
    9≤A 20 12 ∧ A 20 12≤17 ∧ A 21 11≤8 := by
  rcases ports with ⟨_,l1911,h1911,a2011,l2011,h2011⟩
  have low1911 : L 19 11=(A 19 12+L 19 12)/10 :=
    twelfth.low10 19 (by decide)
  have odd1912 : A 20 12=(A 19 12+L 19 12)%10+(A 19 12+H 19 11)%10 :=
    twelfth.odd11 19 (by decide) (by decide)
  rw [h1911,Nat.add_zero] at odd1912
  have bound1912 := (r.bounds 19 (by decide) 12).1
  have bit1912 := (r.bounds 19 (by decide) 12).2.1
  have upper2012 : A 20 12≤17 := by
    by_cases nineValue : A 19 12=9
    · have one : L 19 12=1 := by omega
      have next : A 20 12=9 := by
        simpa only [nineValue,one] using odd1912
      omega
    · have lower : 10≤A 19 12 := by omega
      have remLow : (A 19 12+L 19 12)%10+10=A 19 12+L 19 12 := by omega
      have remHigh : A 19 12%10+10=A 19 12 := by omega
      omega
  have low2011 : L 20 11=(A 20 12+L 20 12)/10 :=
    twelfth.low10 20 (by decide)
  have bit2012 := (r.bounds 20 (by decide) 12).2.1
  have range2012 : 9≤A 20 12 ∧ A 20 12≤17 := by
    constructor <;> omega
  have even2011 : A 21 11=(A 20 11+L 20 11)%10+(A 20 12+H 20 11)%10 :=
    extra.even11 20 (by decide) (by decide)
  rw [a2011,l2011,h2011] at even2011
  change A 21 11=0+(A 20 12+1)%10 at even2011
  have upper2111 : A 21 11≤8 := by omega
  exact ⟨range2012.1,range2012.2,upper2111⟩

#print axioms UniformSixRelaxationProbe.Query22C0NinePlateauNextBound.nine_plateau_next_bound
end UniformSixRelaxationProbe.Query22C0NinePlateauNextBound
