import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenPorts
import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenPositiveNinthBackward

/-! Generic M14 transport of the frozen branch source.
The numerical declarations and core proof bodies are preserved exactly.
The complete generic parent remains attached; native verification is pending. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenReturnFourteenPorts
open Query22C0GenericFourteenRowTwentyFour Query22C0GenericFourteenPositiveNinthBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def ReducedFourteenPredecessors (A L : Nat → Nat → Nat) : Prop :=
  (A 25 10=10 ∧ L 25 10=0 ∧ A 26 10=0 ∧ L 26 9=0) ∨
  (A 25 10=14 ∧ L 25 10=1 ∧ A 26 10=9 ∧ L 26 9=1 ∧ L 26 10=1) ∨
  (A 25 10=9 ∧ L 25 10=1 ∧ A 26 10=9 ∧ L 26 9=1 ∧ L 26 10=1)

structure ReturnFourteenBackwardProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ReturnFourteenPorts A L H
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
  modes : ReducedFourteenPredecessors A L

theorem fourteen_return_fourteen_backward_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : ReturnFourteenPorts A L H) :
    ReturnFourteenBackwardProfile A L H := by
  have row24 := fourteen_row_twenty_four_core r p.original.original.original
  have b268 := (r.bounds 26 (by decide) 8).2.1
  have a2410bound := (r.bounds 24 (by decide) 10).1
  have b2410 := (r.bounds 24 (by decide) 10).2.1
  have bone : L 26 8=1 := by
    by_cases zero : L 26 8=0
    · have selected : L 26 7=1 ∧ A 25 10=0 := by
        rcases p.predecessors with first | second | third | fourth | fifth
        · exact ⟨first.1,first.2.2.1⟩
        · have other := second.2.1; omega
        · have other := third.2.1; omega
        · have other := fourth.1; omega
        · have other := fifth.2.1; omega
      have aone := selected.1
      have xzero := selected.2
      have selected24 : A 24 9=9 ∧ L 24 9=1 ∧ L 24 8=1 := by
        rcases row24.modes with small | large
        · have other := small.1; omega
        · exact large.2
      have a249 := selected24.1
      have l249 := selected24.2.1
      have high249 : H 24 9=(A 24 9+H 24 8)/10 :=
        r.high 24 (by decide) 9 (by decide) (by decide)
      have h249 : H 24 9=0 := by simpa only [a249,row24.high248] using high249
      have low249 : L 24 9=(A 24 10+L 24 10)/10 :=
        r.low 24 (by decide) 9 (by decide) (by decide)
      have lower2410 : 9≤A 24 10 := by omega
      have even249 : A 25 9=(A 24 9+L 24 9)%10+(A 24 10+H 24 9)%10 :=
        r.even 24 (by decide) (by decide) 9 (by decide) (by decide)
      rw [a249,l249,h249,Nat.add_zero] at even249
      change A 25 9=0+A 24 10%10 at even249
      have same259 : A 25 9=A 24 10%10 := by simpa only [Nat.zero_add] using even249
      have relation := p.original.step259
      have a259 : A 25 9=3 := by omega
      have thirteen : A 24 10=13 := by omega
      have even2410 : A 25 10=(A 24 10+L 24 10)%10+(A 24 11+H 24 10)%10 :=
        r.even 24 (by decide) (by decide) 10 (by decide) (by decide)
      have rem : (13+L 24 10)%10=3+L 24 10 := by omega
      rw [thirteen,rem,xzero] at even2410
      omega
    · omega
  have back := fourteen_positive_ninth_backward_core r p.original bone
  have aone := back.inlet267
  have modes : ReducedFourteenPredecessors A L := by
    rcases p.predecessors with first | second | third | fourth | fifth
    · have other := first.2.1; omega
    · have other := second.1; omega
    · exact Or.inl ⟨third.2.2.1,third.2.2.2.1,third.2.2.2.2.1,third.2.2.2.2.2⟩
    · have eone : L 25 10=1 := by have eq := fourth.2.2.1; omega
      exact Or.inr (Or.inl
        ⟨fourth.2.1,eone,fourth.2.2.2.1,fourth.2.2.2.2.1,fourth.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr
        ⟨fifth.2.2.1,fifth.2.2.2.1,fifth.2.2.2.2.1,
          fifth.2.2.2.2.2.1,fifth.2.2.2.2.2.2⟩)
  exact ⟨p,back.row24,back.inlet267,bone,back.coefficient249,back.inlet249,
    back.inlet248,back.high249,back.coefficient2410,back.high2410,
    back.coefficient239,back.inlet239,back.high239,back.coefficient2310,
    back.inlet2310,back.high2310,modes⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward.fourteen_return_fourteen_backward_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenReturnFourteenBackward
