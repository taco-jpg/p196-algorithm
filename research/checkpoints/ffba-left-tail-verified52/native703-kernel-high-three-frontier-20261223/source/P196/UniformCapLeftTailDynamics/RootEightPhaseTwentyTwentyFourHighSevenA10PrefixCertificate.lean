import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Eight exact seeded finite obligations for the actual low-three A10 arm.
The seeds are P.take4=[7,3,3,6] and A.take4=[7,10,10,10].
They are derived from the existing six-cell row, not new physical premises.
Each closed obligation has a separate kernel proof and public dependency audit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenA10PrefixCertificate

def inv (ys seed : List Nat) (l r p : Nat) : List (List Nat) :=
  prefixPreimages ys seed l 0 r 0 p ++
    prefixPreimages ys seed l 0 r 1 (p+1)

def p7336 : List Nat := [7,3,3,6]
def a10Four : List Nat := [7,10,10,10]
def a10Seven : List Nat := [7,10,10,10,6,10,9]

def a10LowThreeNineTargets : List (List Nat) := [
  [7,12,12,9,5,2,1,3,10],
  [7,12,12,9,5,2,1,3,11],
  [7,12,12,9,5,2,5,13,9],
  [7,12,12,9,5,2,5,13,10],
  [7,12,12,9,5,2,5,13,14],
  [7,12,12,9,5,2,5,13,15],
  [7,12,12,9,5,6,11,7,9],
  [7,12,12,9,5,6,11,7,10]]

def a10SevenCheck (ys : List Nat) : Bool :=
  (inv ys p7336 1 0 1).all (fun ps =>
    (inv (10::ps.take 8) a10Four 0 0 4).all (fun a =>
      decide (inv a [13] 1 1 0=[] ∨ a.take 7=a10Seven)))

theorem a10_nine_target_properties
    (ys : List Nat) (hy : ys∈a10LowThreeNineTargets) :
    ys.length=9 ∧
      ∃ e T, (e=2 ∨ e=6) ∧ ys=[7,12,12,9,5,e]++T := by
  simp only [a10LowThreeNineTargets,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,2,[1,3,10],Or.inl rfl,rfl⟩
  · exact ⟨rfl,2,[1,3,11],Or.inl rfl,rfl⟩
  · exact ⟨rfl,2,[5,13,9],Or.inl rfl,rfl⟩
  · exact ⟨rfl,2,[5,13,10],Or.inl rfl,rfl⟩
  · exact ⟨rfl,2,[5,13,14],Or.inl rfl,rfl⟩
  · exact ⟨rfl,2,[5,13,15],Or.inl rfl,rfl⟩
  · exact ⟨rfl,6,[11,7,9],Or.inr rfl,rfl⟩
  · exact ⟨rfl,6,[11,7,10],Or.inr rfl,rfl⟩

theorem a10_seven_case_0_10 :
    a10SevenCheck [7,12,12,9,5,2,1,3,10]=true := by
  decide +kernel

theorem a10_seven_case_0_11 :
    a10SevenCheck [7,12,12,9,5,2,1,3,11]=true := by
  decide +kernel

theorem a10_seven_case_2_9 :
    a10SevenCheck [7,12,12,9,5,2,5,13,9]=true := by
  decide +kernel

theorem a10_seven_case_2_10 :
    a10SevenCheck [7,12,12,9,5,2,5,13,10]=true := by
  decide +kernel

theorem a10_seven_case_2_14 :
    a10SevenCheck [7,12,12,9,5,2,5,13,14]=true := by
  decide +kernel

theorem a10_seven_case_2_15 :
    a10SevenCheck [7,12,12,9,5,2,5,13,15]=true := by
  decide +kernel

theorem a10_seven_case_3_9 :
    a10SevenCheck [7,12,12,9,5,6,11,7,9]=true := by
  decide +kernel

theorem a10_seven_case_3_10 :
    a10SevenCheck [7,12,12,9,5,6,11,7,10]=true := by
  decide +kernel

theorem a10_seven_check
    (ys : List Nat) (hy : ys∈a10LowThreeNineTargets) :
    a10SevenCheck ys=true := by
  simp only [a10LowThreeNineTargets,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a10_seven_case_0_10
  · exact a10_seven_case_0_11
  · exact a10_seven_case_2_9
  · exact a10_seven_case_2_10
  · exact a10_seven_case_2_14
  · exact a10_seven_case_2_15
  · exact a10_seven_case_3_9
  · exact a10_seven_case_3_10

theorem a10_seven_of_memberships
    (ys ps a s : List Nat)
    (hy : ys∈a10LowThreeNineTargets)
    (hp : ps∈inv ys p7336 1 0 1)
    (ha : a∈inv (10::ps.take 8) a10Four 0 0 4)
    (hs : s∈inv a [13] 1 1 0) :
    a.take 7=a10Seven := by
  have hOuter := (List.all_eq_true.mp (a10_seven_check ys hy)) ps hp
  have hInner := (List.all_eq_true.mp hOuter) a ha
  have hChoice : inv a [13] 1 1 0=[] ∨ a.take 7=a10Seven :=
    of_decide_eq_true hInner
  rcases hChoice with hEmpty | hPrefix
  · have hf : False := by
      simpa only [hEmpty,List.not_mem_nil] using hs
    exact False.elim hf
  · exact hPrefix

#print axioms a10_nine_target_properties
#print axioms a10_seven_case_0_10
#print axioms a10_seven_case_0_11
#print axioms a10_seven_case_2_9
#print axioms a10_seven_case_2_10
#print axioms a10_seven_case_2_14
#print axioms a10_seven_case_2_15
#print axioms a10_seven_case_3_9
#print axioms a10_seven_case_3_10
#print axioms a10_seven_check
#print axioms a10_seven_of_memberships
end PhaseTwentyTwentyFourHighSevenA10PrefixCertificate
end UniformCapLeftTailDynamics
