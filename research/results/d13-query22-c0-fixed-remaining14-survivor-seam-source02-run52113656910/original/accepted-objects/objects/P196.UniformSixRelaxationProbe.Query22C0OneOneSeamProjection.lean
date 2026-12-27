import P196.UniformSixRelaxationProbe.Query22ObservedEleventhSurvivorProfile

/-! Project the already retained one-one seam intersection on the SAME
arrays. The four alternatives are necessary correlations, not realization
claims. The complete original survivor and observed profiles are retained.
No recurrence, scalar classification, hidden period or finite search is
introduced by this consumer. -/
namespace UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
open Query22ThirdObservedLapTenthRules Query22C0LaterTailPropagation
open Query22C0SurvivorSeamIntersection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def CorrelatedTuple (A L H : Nat → Nat → Nat)
    (m q h a b : Nat) : Prop :=
  A 14 11=m ∧ A 17 9=q ∧ H 17 9=h ∧ A 18 9=a ∧ A 19 8=b ∧ L 17 9=1

def OneOneCorrelations (A L H : Nat → Nat → Nat) : Prop :=
  CorrelatedTuple A L H 12 9 0 9 5 ∨
  CorrelatedTuple A L H 16 9 0 9 5 ∨
  CorrelatedTuple A L H 14 14 1 9 5 ∨
  CorrelatedTuple A L H 15 15 1 11 7

private theorem actual_one_one_modes {A L H : Nat → Nat → Nat}
    (later : LaterTailIntersection A L H)
    (one : L 18 7=1) (second : L 18 8=1) : OneOneModes A L := by
  rcases later.modes with branch | branch | branch | branch
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · exact False.elim ((by decide : (1 : Nat)≠0) (second.symm.trans branch.2.1))
  · exact branch.2.2

private theorem actual_one_one_seam {A L H : Nat → Nat → Nat}
    (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (second : L 18 8=1) :
    Query22NinthDepthSeamIntersection.OneOneCases
      (fun i d => A (i+12) d) (fun i d => L (i+12) d)
      (fun i d => H (i+12) d) := by
  rcases full.2.2 with branch | branch | branch
  · exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans branch.1))
  · exact False.elim ((by decide : (1 : Nat)≠0) (second.symm.trans branch.2.1))
  · exact branch.2.2

private theorem coefficient_pairs {A L H : Nat → Nat → Nat}
    (ports : LaterTailPorts A L H) (modes : OneOneModes A L) :
    (A 14 11=12 ∧ A 17 9=9) ∨
    (A 14 11=16 ∧ A 17 9=9) ∨
    (A 14 11=14 ∧ A 17 9=14) ∨
    (A 14 11=15 ∧ A 17 9=15) := by
  have step := ports.step13
  rcases modes with ⟨a,e,_f,_d,q⟩ | ⟨a,e,_f,_d,q⟩ | ⟨a,sum,_d,q⟩
  · exact Or.inl ⟨by omega,q⟩
  · exact Or.inr (Or.inl ⟨by omega,q⟩)
  · by_cases e : L 13 11=0
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
    · have eone : L 13 11=1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

private theorem seam_projection {A L H : Nat → Nat → Nat}
    (seam : Query22NinthDepthSeamIntersection.OneOneCases
      (fun i d => A (i+12) d) (fun i d => L (i+12) d)
      (fun i d => H (i+12) d)) :
    (A 17 9=9 ∧ L 17 9=1 ∧ H 17 9=0 ∧ A 18 9=9 ∧ A 19 8=5) ∨
    (A 17 9=14 ∧ L 17 9=1 ∧ H 17 9=1 ∧ A 18 9=9 ∧ A 19 8=5) ∨
    (A 17 9=15 ∧ L 17 9=1 ∧ H 17 9=1 ∧ A 18 9=11 ∧ A 19 8=7) ∨
    (A 17 9=16 ∧ L 17 9=0 ∧ H 17 9=1 ∧ A 18 9=12 ∧ A 19 8=8) := by
  rcases seam with ⟨choice,a,b,_l,_h⟩ | fifteen | sixteen
  · rcases choice with ⟨q,l,h⟩ | ⟨q,l,h⟩
    · exact Or.inl ⟨q,l,h,a,b⟩
    · exact Or.inr (Or.inl ⟨q,l,h,a,b⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨fifteen.1,fifteen.2.1,fifteen.2.2.2.2.1,
        fifteen.2.2.1,fifteen.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨sixteen.1,sixteen.2.1,sixteen.2.2.2.2.1,
        sixteen.2.2.1,sixteen.2.2.2.1⟩))

/-- Intersect only the existing tail coefficient equation and the full
existing one-one seam. All four correlated alternatives are retained. -/
theorem nine_tail_one_one_correlations {A L H : Nat → Nat → Nat}
    (later : LaterTailIntersection A L H) (full : ShiftedBoundarySeam A L H)
    (one : L 18 7=1) (second : L 18 8=1) :
    OneOneCorrelations A L H := by
  have pairs := coefficient_pairs later.ports (actual_one_one_modes later one second)
  have seam := seam_projection (actual_one_one_seam full one second)
  simp only [OneOneCorrelations,CorrelatedTuple]
  rcases pairs with pair | pair | pair | pair <;>
    rcases seam with branch | branch | branch | branch <;> omega

private theorem projected_not_sixteen {A L H : Nat → Nat → Nat}
    (correlated : OneOneCorrelations A L H) : A 17 9≠16 := by
  rcases correlated with branch | branch | branch | branch
  all_goals
    have q := branch.2.1
    omega

/-- Retain the complete survivor, with the new projection attached only to
the actual one-one branch. The Seven alternative is excluded here by its
existing zero first bit, not by a new classification. -/
structure RetainedOneOneProfile (A L H : Nat → Nat → Nat) : Prop where
  original : SurvivorSeamProfile A L H
  correlated : L 18 7=1 → L 18 8=1 → OneOneCorrelations A L H
  not_sixteen : L 18 7=1 → L 18 8=1 → A 17 9≠16

theorem retained_one_one_profile {A L H : Nat → Nat → Nat}
    (original : SurvivorSeamProfile A L H) : RetainedOneOneProfile A L H := by
  have result : L 18 7=1 → L 18 8=1 → OneOneCorrelations A L H := by
    intro one second
    rcases original.branches with nine | seven
    · exact nine_tail_one_one_correlations
        nine.original.later.intersection original.seam one second
    · have zero : L 18 7=0 := seven.later.original.2.2.2.2.2.1
      exact False.elim ((by decide : (1 : Nat)≠0) (one.symm.trans zero))
  exact ⟨original,result,fun one second => projected_not_sixteen (result one second)⟩

/-- The same observed Rules and explicit eleventh boundary supply the
complete old observed profile, including its derived zero carry. -/
theorem observed_one_one_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) :
    Query22ObservedEleventhSurvivorProfile.ObservedProfile A L H ∧
      RetainedOneOneProfile A L H := by
  have original :=
    Query22ObservedEleventhSurvivorProfile.observed_eleventh_survivor_profile
      r extra values inlets
  exact ⟨original,retained_one_one_profile original.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0OneOneSeamProjection.nine_tail_one_one_correlations
#print axioms UniformSixRelaxationProbe.Query22C0OneOneSeamProjection.retained_one_one_profile
#print axioms UniformSixRelaxationProbe.Query22C0OneOneSeamProjection.observed_one_one_profile
end UniformSixRelaxationProbe.Query22C0OneOneSeamProjection
