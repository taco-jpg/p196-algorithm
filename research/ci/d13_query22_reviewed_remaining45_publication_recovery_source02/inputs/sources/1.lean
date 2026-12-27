import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneDepthTwelve

/-! Further necessary ports of the two retained M17/f1 tails.
The valid old24 window starts at row12. Its existing Sixth and Seventh
profiles supply the same-array ports below. Every original tail and
third-lap fact is retained. No window starting at row24, hidden period,
new depth law, or converse realization is asserted. -/
namespace UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile
open Query22ThirdObservedLapTenthRules Query22C0SeventeenOneDepthTwelve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eqn : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eqn] at split
  have rem : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem remainder_one (n : Nat) (lower : 10≤n) (upper : n≤19) :
    n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  omega

structure ShiftedEarlyProfile (A L H : Nat → Nat → Nat) : Prop where
  coefficient196 : A 19 6=10
  coefficient197 : A 19 7=9
  coefficient216 : A 21 6=11
  coefficient226 : A 22 6=2
  inlet216 : L 21 6=0
  high196 : H 19 6=1
  high197 : H 19 7=1

/-- Exact public profile reuse at offset12, with no selected carry premise. -/
theorem shifted_early_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    ShiftedEarlyProfile A L H := by
  let a : Nat → Nat → Nat := fun i d => A (i+12) d
  let l : Nat → Nat → Nat := fun i d => L (i+12) d
  let h : Nat → Nat → Nat := fun i d => H (i+12) d
  have rules : Query22TwoLapTwentyFourRules.Rules a l h := r.base.shifted.base
  have vals : Query22TwoLapFiniteModel.Values a := values.2
  have lows : Query22TwoLapFiniteModel.Inlets l := inlets.2
  obtain ⟨_,cs,ls,_⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h rules vals lows
  rcases cs with ⟨_,_,a19,_,a21,a22,_,_⟩
  rcases ls with ⟨_,_,_,l21,_,_,_,_,_⟩
  have a196 : A 19 6=10 := a19
  have a216 : A 21 6=11 := a21
  have a226 : A 22 6=2 := a22
  have l216 : L 21 6=0 := l21
  have seventh := (Query22SeventhEighthProfile.seventh_eighth_profile a l h rules vals lows).1
  have a197 : A 19 7=9 := seventh.2.2.2.1
  have high196 := r.high 19 (by decide) 6 (by decide) (by decide)
  have band196 := decimal_band (A 19 6+H 19 5) (H 19 6) high196
  have bit195 := (r.bounds 19 (by decide) 5).2.2
  have h196 : H 19 6=1 := by omega
  have high197 := r.high 19 (by decide) 7 (by decide) (by decide)
  rw [a197,h196] at high197
  have h197 : H 19 7=1 := high197
  exact ⟨a196,a197,a216,a226,l216,h196,h197⟩

def LateSixRows (A L : Nat → Nat → Nat) : Prop :=
  A 21 8=6 ∧ L 21 8=0 ∧ L 28 4=1 ∧ A 22 8=12 ∧
  A 23 7=7 ∧ L 23 7=1 ∧ A 24 7=15 ∧
  A 25 6=9 ∧ L 25 6=1 ∧ A 26 6=9 ∧ L 26 6=0

/-- L(26,6) is deliberately not selected in this alternative. -/
def LateSevenRows (A L : Nat → Nat → Nat) : Prop :=
  A 21 8=7 ∧ L 21 8=0 ∧ L 28 4=0 ∧ A 22 8=14 ∧
  A 23 7=9 ∧ L 23 7=0 ∧ A 24 7=18 ∧
  A 25 6=12 ∧ L 25 6=1 ∧ A 26 6=5

structure LateTailProfile (A L H : Nat → Nat → Nat) : Prop where
  original : TwoTailProfile A L H
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  high216 : H 21 6=1
  coefficient227 : A 22 7=13
  inlet226 : L 22 6=1
  inlet227 : L 22 7=1
  coefficient236 : A 23 6=6
  left_bit : L 26 4=0
  inlet246 : L 24 6=1
  inlet265 : L 26 5=0
  inlet218 : L 21 8=0
  branches : LateSixRows A L ∨ LateSevenRows A L
  nine_tail_correlation : A 19 9=9 → H 19 7+L 20 9+L 28 4=2
  ten_tail_correlation : A 19 9=10 → H 19 7+L 19 9+L 28 4=1
  nine_tail_reduced : A 19 9=9 → L 20 9+L 28 4=1
  ten_tail_reduced : A 19 9=10 → L 19 9=0 ∧ L 28 4=0 ∧ LateSevenRows A L

/-- Shared late rows independent of the M17-specific predecessor. -/
structure LateRowsProfile (A L H : Nat → Nat → Nat) : Prop where
  third : Query22ThirdLapPartialProfile.PartialProfile A L
  early : ShiftedEarlyProfile A L H
  high216 : H 21 6=1
  coefficient227 : A 22 7=13
  inlet226 : L 22 6=1
  inlet227 : L 22 7=1
  coefficient236 : A 23 6=6
  left_bit : L 26 4=0
  inlet246 : L 24 6=1
  inlet265 : L 26 5=0
  inlet218 : L 21 8=0
  branches : LateSixRows A L ∨ LateSevenRows A L

/-- Reuse the existing late-row proof under its minimal same-array inputs.
No M17 coefficient, carry branch, or physical realization is assumed. -/
theorem late_rows_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (early : ShiftedEarlyProfile A L H)
    (a217 : A 21 7=6) (l217 : L 21 7=0)
    (range218 : 5≤A 21 8 ∧ A 21 8≤8) : LateRowsProfile A L H := by
  have high216 : H 21 6=(A 21 6+H 21 5)/10 :=
    r.high 21 (by decide) 6 (by decide) (by decide)
  have band216 := decimal_band (A 21 6+H 21 5) (H 21 6) high216
  have bit215 := (r.bounds 21 (by decide) 5).2.2
  have h216 : H 21 6=1 := by have a := early.coefficient216; omega
  have high217 : H 21 7=(A 21 7+H 21 6)/10 :=
    r.high 21 (by decide) 7 (by decide) (by decide)
  rw [a217,h216] at high217
  have h217 : H 21 7=0 := high217
  have odd217 : A 22 7=(A 21 7+L 21 7)%10+(A 21 7+H 21 6)%10 :=
    r.odd 21 (by decide) (by decide) 7 (by decide) (by decide)
  rw [a217,l217,h216] at odd217
  have a227 : A 22 7=13 := odd217
  have low226 : L 22 6=(A 22 7+L 22 7)/10 :=
    r.low 22 (by decide) 6 (by decide) (by decide)
  have band226 := decimal_band (A 22 7+L 22 7) (L 22 6) low226
  have bit227 := (r.bounds 22 (by decide) 7).2.1
  have l226 : L 22 6=1 := by omega
  have high226 : H 22 6=(A 22 6+H 22 5)/10 :=
    r.high 22 (by decide) 6 (by decide) (by decide)
  have highband226 := decimal_band (A 22 6+H 22 5) (H 22 6) high226
  have bit225 := (r.bounds 22 (by decide) 5).2.2
  have h226 : H 22 6=0 := by have a := early.coefficient226; omega
  have even226 : A 23 6=(A 22 6+L 22 6)%10+(A 22 7+H 22 6)%10 :=
    r.even 22 (by decide) (by decide) 6 (by decide) (by decide)
  rw [early.coefficient226,l226,a227,h226] at even226
  have a236 : A 23 6=6 := even226
  have left : L 26 4=0 := by have seam := third.left_seam.2.1; omega
  have a246 : A 24 6=12 := by have seam := third.left_seam.1; omega
  have l236 : L 23 6=0 := by have seam := third.left_seam.2.2; omega
  have a255 : A 25 5=2 := by have eqn := third.left_fifth.1; omega
  have l255 : L 25 5=1 := by have eqn := third.left_fifth.2.1; omega
  have a265 : A 26 5=6 := by have eqn := third.left_fifth.2.2.1; omega
  have a275 : A 27 5=11+4*L 28 4 := third.left_fifth.2.2.2.1
  have right_bit := third.left_bit_bounds.2

  have low217 : L 21 7=(A 21 8+L 21 8)/10 :=
    r.low 21 (by decide) 7 (by decide) (by decide)
  have band217 := decimal_band (A 21 8+L 21 8) (L 21 7) low217
  have small218 : A 21 8+L 21 8≤9 := by omega
  have bit218 := (r.bounds 21 (by decide) 8).2.1
  have rem218low : (A 21 8+L 21 8)%10=A 21 8+L 21 8 :=
    Nat.mod_eq_of_lt (by omega)
  have rem218 : A 21 8%10=A 21 8 := Nat.mod_eq_of_lt (by omega)
  have odd218 : A 22 8=(A 21 8+L 21 8)%10+(A 21 8+H 21 7)%10 :=
    r.odd 21 (by decide) (by decide) 8 (by decide) (by decide)
  rw [h217,Nat.add_zero,rem218low,rem218] at odd218
  have linear228 : A 22 8=2*A 21 8+L 21 8 := by omega
  have range228 : 10≤A 22 8 ∧ A 22 8≤17 := by constructor <;> omega
  have low227 : L 22 7=(A 22 8+L 22 8)/10 :=
    r.low 22 (by decide) 7 (by decide) (by decide)
  have band227 := decimal_band (A 22 8+L 22 8) (L 22 7) low227
  have bit228 := (r.bounds 22 (by decide) 8).2.1
  have l227 : L 22 7=1 := by omega
  have high227 : H 22 7=(A 22 7+H 22 6)/10 :=
    r.high 22 (by decide) 7 (by decide) (by decide)
  rw [a227,h226] at high227
  have h227 : H 22 7=1 := high227
  have rem228 := remainder_one (A 22 8+1) (by omega) (by omega)
  have even227 : A 23 7=(A 22 7+L 22 7)%10+(A 22 8+H 22 7)%10 :=
    r.even 22 (by decide) (by decide) 7 (by decide) (by decide)
  rw [a227,l227,h227] at even227
  change A 23 7=4+(A 22 8+1)%10 at even227
  have linear237 : A 23 7+5=A 22 8 := by omega
  have low236 : L 23 6=(A 23 7+L 23 7)/10 :=
    r.low 23 (by decide) 6 (by decide) (by decide)
  have band236 := decimal_band (A 23 7+L 23 7) (L 23 6) low236
  have small237 : A 23 7+L 23 7≤9 := by omega
  have bit237 := (r.bounds 23 (by decide) 7).2.1
  have high236 : H 23 6=(A 23 6+H 23 5)/10 :=
    r.high 23 (by decide) 6 (by decide) (by decide)
  have highband236 := decimal_band (A 23 6+H 23 5) (H 23 6) high236
  have bit235 := (r.bounds 23 (by decide) 5).2.2
  have h236 : H 23 6=0 := by omega
  have rem237low : (A 23 7+L 23 7)%10=A 23 7+L 23 7 :=
    Nat.mod_eq_of_lt (by omega)
  have rem237 : A 23 7%10=A 23 7 := Nat.mod_eq_of_lt (by omega)
  have odd237 : A 24 7=(A 23 7+L 23 7)%10+(A 23 7+H 23 6)%10 :=
    r.odd 23 (by decide) (by decide) 7 (by decide) (by decide)
  rw [h236,Nat.add_zero,rem237low,rem237] at odd237
  have linear247 : A 24 7=2*A 23 7+L 23 7 := by omega
  have range247 : 10≤A 24 7 ∧ A 24 7≤18 := by constructor <;> omega
  have low246 : L 24 6=(A 24 7+L 24 7)/10 :=
    r.low 24 (by decide) 6 (by decide) (by decide)
  have band246 := decimal_band (A 24 7+L 24 7) (L 24 6) low246
  have bit247 := (r.bounds 24 (by decide) 7).2.1
  have l246 : L 24 6=1 := by omega
  have high246 : H 24 6=(A 24 6+H 24 5)/10 :=
    r.high 24 (by decide) 6 (by decide) (by decide)
  have highband246 := decimal_band (A 24 6+H 24 5) (H 24 6) high246
  have bit245 := (r.bounds 24 (by decide) 5).2.2
  have h246 : H 24 6=1 := by omega
  have rem247 := remainder_one (A 24 7+1) (by omega) (by omega)
  have even246 : A 25 6=(A 24 6+L 24 6)%10+(A 24 7+H 24 6)%10 :=
    r.even 24 (by decide) (by decide) 6 (by decide) (by decide)
  rw [a246,l246,h246] at even246
  change A 25 6=3+(A 24 7+1)%10 at even246
  have linear256 : A 25 6+6=A 24 7 := by omega
  have low255 : L 25 5=(A 25 6+L 25 6)/10 :=
    r.low 25 (by decide) 5 (by decide) (by decide)
  have band255 := decimal_band (A 25 6+L 25 6) (L 25 5) low255
  have bit256 := (r.bounds 25 (by decide) 6).2.1
  have range256 : 9≤A 25 6 ∧ A 25 6≤12 := by constructor <;> omega
  have high255 : H 25 5=(A 25 5+H 25 4)/10 :=
    r.high 25 (by decide) 5 (by decide) (by decide)
  have highband255 := decimal_band (A 25 5+H 25 4) (H 25 5) high255
  have bit254 := (r.bounds 25 (by decide) 4).2.2
  have h255 : H 25 5=0 := by omega
  have odd256 : A 26 6=(A 25 6+L 25 6)%10+(A 25 6+H 25 5)%10 :=
    r.odd 25 (by decide) (by decide) 6 (by decide) (by decide)
  rw [h255,Nat.add_zero] at odd256
  have low265 : L 26 5=(A 26 6+L 26 6)/10 :=
    r.low 26 (by decide) 5 (by decide) (by decide)
  have band265 := decimal_band (A 26 6+L 26 6) (L 26 5) low265
  have bit265 := (r.bounds 26 (by decide) 5).2.1
  have bit266 := (r.bounds 26 (by decide) 6).2.1
  have high265 : H 26 5=(A 26 5+H 26 4)/10 :=
    r.high 26 (by decide) 5 (by decide) (by decide)
  have highband265 := decimal_band (A 26 5+H 26 4) (H 26 5) high265
  have bit264 := (r.bounds 26 (by decide) 4).2.2
  have h265 : H 26 5=0 := by omega
  have even265 : A 27 5=(A 26 5+L 26 5)%10+(A 26 6+H 26 5)%10 :=
    r.even 26 (by decide) (by decide) 5 (by decide) (by decide)
  rw [a265,h265,Nat.add_zero] at even265
  have rem265 : (6+L 26 5)%10=6+L 26 5 := Nat.mod_eq_of_lt (by omega)
  rw [rem265] at even265
  have branches : LateSixRows A L ∨ LateSevenRows A L := by
    by_cases nine : A 25 6=9
    · have low_one : L 25 6=1 := by omega
      rw [nine,low_one] at odd256
      have a266 : A 26 6=9 := odd256
      rw [a266] at even265
      change A 27 5=6+L 26 5+9 at even265
      have qone : L 28 4=1 := by omega
      have l265 : L 26 5=0 := by omega
      have l266 : L 26 6=0 := by omega
      apply Or.inl
      unfold LateSixRows
      refine ⟨?_,?_,qone,?_,?_,?_,?_,nine,low_one,a266,l266⟩ <;> omega
    · have ten : 10≤A 25 6 := by omega
      have rem256low := remainder_one (A 25 6+L 25 6) (by omega) (by omega)
      have rem256 := remainder_one (A 25 6) ten (by omega)
      have linear266 : A 26 6+20=2*A 25 6+L 25 6 := by omega
      have small266 : A 26 6≤5 := by omega
      have l265 : L 26 5=0 := by omega
      have rem266 : A 26 6%10=A 26 6 := Nat.mod_eq_of_lt (by omega)
      rw [rem266,l265] at even265
      have qzero : L 28 4=0 := by omega
      have a266 : A 26 6=5 := by omega
      have twelve : A 25 6=12 := by omega
      have low_one : L 25 6=1 := by omega
      apply Or.inr
      unfold LateSevenRows
      refine ⟨?_,?_,qzero,?_,?_,?_,?_,twelve,low_one,a266⟩ <;> omega
  have inlet218 : L 21 8=0 := by
    rcases branches with first | second
    · exact first.2.1
    · exact second.2.1
  have inlet265 : L 26 5=0 := by
    rcases branches with first | second
    · have a266 := first.2.2.2.2.2.2.2.2.2.1
      have l266 := first.2.2.2.2.2.2.2.2.2.2
      omega
    · have a266 := second.2.2.2.2.2.2.2.2.2
      omega
  exact ⟨third,early,h216,a227,l226,l227,a236,left,l246,inlet265,inlet218,branches⟩

/-- The actual shifted observations strengthen the abstract partial profile.
Both late modes are necessary conditions, with no realizability claim. -/
theorem late_tail_profile_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (third : Query22ThirdLapPartialProfile.PartialProfile A L)
    (p : TwoTailProfile A L H) (early : ShiftedEarlyProfile A L H) :
    LateTailProfile A L H := by
  have a217 : A 21 7=6 := p.original.seven.seam.2.2.2.2
  have l217 : L 21 7=0 := p.original.original.anchors.inlet217
  have b197 := (r.bounds 19 (by decide) 7).2.2
  have b209 := (r.bounds 20 (by decide) 9).2.1
  have b199 := (r.bounds 19 (by decide) 9).2.1
  have range218 : 5≤A 21 8 ∧ A 21 8≤8 := by
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,_,_,_,_,last⟩
      constructor <;> omega
    · rcases second with ⟨_,_,_,_,_,_,_,_,_,_,last⟩
      constructor <;> omega
  have shared := late_rows_core r third early a217 l217 range218
  have h216 := shared.high216
  have a227 := shared.coefficient227
  have l226 := shared.inlet226
  have l227 := shared.inlet227
  have a236 := shared.coefficient236
  have left := shared.left_bit
  have l246 := shared.inlet246
  have inlet265 := shared.inlet265
  have inlet218 := shared.inlet218
  have branches := shared.branches
  have nine_correlation : A 19 9=9 → H 19 7+L 20 9+L 28 4=2 := by
    intro is_nine
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,_,_,_,_,eqn⟩
      rcases branches with six | seven
      · have y := six.1
        have q := six.2.2.1
        omega
      · have y := seven.1
        have q := seven.2.2.1
        omega
    · rcases second with ⟨_,_,_,_,_,_,_,is_ten,_,_,_⟩
      omega
  have ten_correlation : A 19 9=10 → H 19 7+L 19 9+L 28 4=1 := by
    intro is_ten
    rcases p.tails with first | second
    · rcases first with ⟨_,_,_,_,_,_,_,is_nine,_,_,_,_⟩
      omega
    · rcases second with ⟨_,_,_,_,_,_,_,_,_,_,eqn⟩
      rcases branches with six | seven
      · have y := six.1
        have q := six.2.2.1
        omega
      · have y := seven.1
        have q := seven.2.2.1
        omega
  have nine_reduced : A 19 9=9 → L 20 9+L 28 4=1 := by
    intro is_nine
    have corr := nine_correlation is_nine
    have high := early.high197
    omega
  have ten_reduced : A 19 9=10 → L 19 9=0 ∧ L 28 4=0 ∧ LateSevenRows A L := by
    intro is_ten
    have corr := ten_correlation is_ten
    have high := early.high197
    have jzero : L 19 9=0 := by omega
    have qzero : L 28 4=0 := by omega
    refine ⟨jzero,qzero,?_⟩
    rcases branches with six | seven
    · have qone := six.2.2.1
      omega
    · exact seven
  exact {
    original := p
    third := third
    early := early
    high216 := h216
    coefficient227 := a227
    inlet226 := l226
    inlet227 := l227
    coefficient236 := a236
    left_bit := left
    inlet246 := l246
    inlet265 := inlet265
    inlet218 := inlet218
    branches := branches
    nine_tail_correlation := nine_correlation
    ten_tail_correlation := ten_correlation
    nine_tail_reduced := nine_reduced
    ten_tail_reduced := ten_reduced }

/-- SAME-array attachment through the valid offset12 observation window. -/
theorem observed_late_tail_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (p : TwoTailProfile A L H) : LateTailProfile A L H := by
  exact late_tail_profile_core r
    (Query22ThirdLapPartialProfile.third_lap_partial_profile r.base values inlets)
    p (shifted_early_profile r values inlets)

#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.shifted_early_profile
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.late_rows_core
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.late_tail_profile_core
#print axioms UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile.observed_late_tail_profile
end UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile
