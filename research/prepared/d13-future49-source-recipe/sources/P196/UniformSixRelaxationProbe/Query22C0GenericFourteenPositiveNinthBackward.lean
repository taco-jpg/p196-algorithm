import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthReturn
import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour

/-! Generic M14 transport of the frozen branch source.
The numerical declarations and core proof bodies are preserved exactly.
The complete generic parent remains attached; native verification is pending. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenNinthReturn
open Query22C0GenericFourteenRowTwentyFour
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure PositiveNinthBackwardProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthReturnProfile A L H
  row24 : RowTwentyFourProfile A L H
  inlet267 : L 26 7=1
  inlet268 : L 26 8=1
  coefficient249 : A 24 9=9
  inlet249 : L 24 9=1
  inlet248 : L 24 8=1
  high249 : H 24 9=0
  coefficient2410 : A 24 10=17
  high2410 : H 24 10=1
  coefficient239 : A 23 9=14
  inlet239 : L 23 9=0
  high239 : H 23 9=1
  coefficient2310 : A 23 10=8
  inlet2310 : L 23 10=0
  high2310 : H 23 10=0

theorem fourteen_positive_ninth_backward_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthReturnProfile A L H)
    (bone : L 26 8=1) : PositiveNinthBackwardProfile A L H := by
  have n := p.original.original
  have row24 := fourteen_row_twenty_four_core r n
  have ba := (r.bounds 26 (by decide) 7).2.1
  have b249 := (r.bounds 24 (by decide) 9).2.1
  have a2410 := (r.bounds 24 (by decide) 10).1
  have b2410 := (r.bounds 24 (by decide) 10).2.1
  have even249 : A 25 9=(A 24 9+L 24 9)%10+(A 24 10+H 24 9)%10 :=
    r.even 24 (by decide) (by decide) 9 (by decide) (by decide)
  have remNext : (A 24 10+H 24 9)%10<10 := Nat.mod_lt _ (by decide)
  have aone : L 26 7=1 := by
    by_cases zero : L 26 7=0
    · have relation := p.step259
      have a259 : A 25 9=17 := by omega
      rcases row24.modes with small | large
      · rcases small.2 with five | fourteen
        · have rem : (5+L 24 9)%10=5+L 24 9 := Nat.mod_eq_of_lt (by omega)
          rw [five,rem] at even249
          omega
        · have rem : (14+L 24 9)%10=4+L 24 9 := by omega
          rw [fourteen,rem] at even249
          omega
      · have other := large.1
        omega
    · omega
  have selected24 : A 24 9=9 ∧ L 24 9=1 ∧ L 24 8=1 := by
    rcases row24.modes with small | large
    · have other := small.1
      omega
    · exact large.2
  have a249 : A 24 9=9 := selected24.1
  have l249 : L 24 9=1 := selected24.2.1
  have l248 : L 24 8=1 := selected24.2.2
  have high249 : H 24 9=(A 24 9+H 24 8)/10 :=
    r.high 24 (by decide) 9 (by decide) (by decide)
  have h249 : H 24 9=0 := by simpa only [a249,row24.high248] using high249
  have low249 : L 24 9=(A 24 10+L 24 10)/10 :=
    r.low 24 (by decide) 9 (by decide) (by decide)
  have lower2410 : 9≤A 24 10 := by omega
  have same259 : A 25 9=A 24 10%10 := by
    have step := even249
    rw [a249,l249,h249,Nat.add_zero] at step
    change A 25 9=0+A 24 10%10 at step
    simpa only [Nat.zero_add] using step
  have relation := p.step259
  have a259 : A 25 9=7 := by omega
  have a2410seventeen : A 24 10=17 := by omega
  have high2410 : H 24 10=(A 24 10+H 24 9)/10 :=
    r.high 24 (by decide) 10 (by decide) (by decide)
  have h2410 : H 24 10=1 := by simpa only [a2410seventeen,h249] using high2410
  have b237 := (r.bounds 23 (by decide) 7).2.2
  have b239 := (r.bounds 23 (by decide) 9).2.1
  have a239bound := (r.bounds 23 (by decide) 9).1
  have high238 : H 23 8=(A 23 8+H 23 7)/10 :=
    r.high 23 (by decide) 8 (by decide) (by decide)
  have h238 : H 23 8=1 := by rw [n.coefficient238] at high238; omega
  have low238 : L 23 8=(A 23 9+L 23 9)/10 :=
    r.low 23 (by decide) 8 (by decide) (by decide)
  have band239 : 10≤A 23 9+L 23 9 ∧ A 23 9+L 23 9≤19 := by
    rw [n.inlet238] at low238
    constructor <;> omega
  have odd239 : A 24 9=(A 23 9+L 23 9)%10+(A 23 9+H 23 8)%10 :=
    r.odd 23 (by decide) (by decide) 9 (by decide) (by decide)
  have rem239low : (A 23 9+L 23 9)%10+10=A 23 9+L 23 9 := by omega
  have rem239high : (A 23 9+1)%10+10=A 23 9+1 := by omega
  rw [a249,h238] at odd239
  have a239 : A 23 9=14 := by omega
  have l239 : L 23 9=0 := by omega
  have high239 : H 23 9=(A 23 9+H 23 8)/10 :=
    r.high 23 (by decide) 9 (by decide) (by decide)
  have h239 : H 23 9=1 := by simpa only [a239,h238] using high239
  have b2310 := (r.bounds 23 (by decide) 10).2.1
  have low239 : L 23 9=(A 23 10+L 23 10)/10 :=
    r.low 23 (by decide) 9 (by decide) (by decide)
  have small2310 : A 23 10+L 23 10≤9 := by rw [l239] at low239; omega
  have odd2310 : A 24 10=(A 23 10+L 23 10)%10+(A 23 10+H 23 9)%10 :=
    r.odd 23 (by decide) (by decide) 10 (by decide) (by decide)
  have rem2310low : (A 23 10+L 23 10)%10=A 23 10+L 23 10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [a2410seventeen,h239,rem2310low] at odd2310
  have notNine : A 23 10≠9 := by
    intro nine
    have zero : L 23 10=0 := by omega
    rw [nine,zero] at odd2310
    omega
  have rem2310high : (A 23 10+1)%10=A 23 10+1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [rem2310high] at odd2310
  have a2310 : A 23 10=8 := by omega
  have l2310 : L 23 10=0 := by omega
  have high2310 : H 23 10=(A 23 10+H 23 9)/10 :=
    r.high 23 (by decide) 10 (by decide) (by decide)
  have h2310 : H 23 10=0 := by simpa only [a2310,h239] using high2310
  exact ⟨p,row24,aone,bone,a249,l249,l248,h249,a2410seventeen,h2410,
    a239,l239,h239,a2310,l2310,h2310⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward.fourteen_positive_ninth_backward_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward
