import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal78NextElevenExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row79 (u v : Fin 19) (f : Fin 2) : List Nat :=
  (step 78 [7,4,u.val,v.val] f.val).take 4

def next (u v : Fin 19) (f g : Fin 2) : List Nat :=
  (step 79 (row79 u v f) g.val).take 4

/-- An inverse calculation on two new local edges. The two inlet bits are
kept independent until the actual attachment identifies their SAME rows. -/
private theorem checked_0 : ∀ (v : Fin 19) (f g : Fin 2),
    next (0 : Fin 19) v f g=[17,3,1,11] →
      0=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_1 : ∀ (v : Fin 19) (f g : Fin 2),
    next (1 : Fin 19) v f g=[17,3,1,11] →
      1=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_2 : ∀ (v : Fin 19) (f g : Fin 2),
    next (2 : Fin 19) v f g=[17,3,1,11] →
      2=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_3 : ∀ (v : Fin 19) (f g : Fin 2),
    next (3 : Fin 19) v f g=[17,3,1,11] →
      3=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_4 : ∀ (v : Fin 19) (f g : Fin 2),
    next (4 : Fin 19) v f g=[17,3,1,11] →
      4=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_5 : ∀ (v : Fin 19) (f g : Fin 2),
    next (5 : Fin 19) v f g=[17,3,1,11] →
      5=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_6 : ∀ (v : Fin 19) (f g : Fin 2),
    next (6 : Fin 19) v f g=[17,3,1,11] →
      6=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_7 : ∀ (v : Fin 19) (f g : Fin 2),
    next (7 : Fin 19) v f g=[17,3,1,11] →
      7=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_8 : ∀ (v : Fin 19) (f g : Fin 2),
    next (8 : Fin 19) v f g=[17,3,1,11] →
      8=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_9 : ∀ (v : Fin 19) (f g : Fin 2),
    next (9 : Fin 19) v f g=[17,3,1,11] →
      9=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_10 : ∀ (v : Fin 19) (f g : Fin 2),
    next (10 : Fin 19) v f g=[17,3,1,11] →
      10=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_11 : ∀ (v : Fin 19) (f g : Fin 2),
    next (11 : Fin 19) v f g=[17,3,1,11] →
      11=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_12 : ∀ (v : Fin 19) (f g : Fin 2),
    next (12 : Fin 19) v f g=[17,3,1,11] →
      12=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_13 : ∀ (v : Fin 19) (f g : Fin 2),
    next (13 : Fin 19) v f g=[17,3,1,11] →
      13=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_14 : ∀ (v : Fin 19) (f g : Fin 2),
    next (14 : Fin 19) v f g=[17,3,1,11] →
      14=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_15 : ∀ (v : Fin 19) (f g : Fin 2),
    next (15 : Fin 19) v f g=[17,3,1,11] →
      15=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_16 : ∀ (v : Fin 19) (f g : Fin 2),
    next (16 : Fin 19) v f g=[17,3,1,11] →
      16=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_17 : ∀ (v : Fin 19) (f g : Fin 2),
    next (17 : Fin 19) v f g=[17,3,1,11] →
      17=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

private theorem checked_18 : ∀ (v : Fin 19) (f g : Fin 2),
    next (18 : Fin 19) v f g=[17,3,1,11] →
      18=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  unfold next row79
  decide +kernel

theorem inverse_next_eleven (u v : Fin 19) (f g : Fin 2)
    (h : next u v f g=[17,3,1,11]) :
    u.val=15 ∧ v.val=9 ∧ f.val=0 ∧ g.val=0 := by
  have hu := u.isLt
  have values : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 ∨ u.val=4 ∨ u.val=5 ∨ u.val=6 ∨ u.val=7 ∨ u.val=8 ∨ u.val=9 ∨ u.val=10 ∨ u.val=11 ∨ u.val=12 ∨ u.val=13 ∨ u.val=14 ∨ u.val=15 ∨ u.val=16 ∨ u.val=17 ∨ u.val=18 := by omega
  rcases values with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ue : u=(0 : Fin 19) := Fin.ext h0
    subst u
    exact checked_0 v f g h
  · have ue : u=(1 : Fin 19) := Fin.ext h1
    subst u
    exact checked_1 v f g h
  · have ue : u=(2 : Fin 19) := Fin.ext h2
    subst u
    exact checked_2 v f g h
  · have ue : u=(3 : Fin 19) := Fin.ext h3
    subst u
    exact checked_3 v f g h
  · have ue : u=(4 : Fin 19) := Fin.ext h4
    subst u
    exact checked_4 v f g h
  · have ue : u=(5 : Fin 19) := Fin.ext h5
    subst u
    exact checked_5 v f g h
  · have ue : u=(6 : Fin 19) := Fin.ext h6
    subst u
    exact checked_6 v f g h
  · have ue : u=(7 : Fin 19) := Fin.ext h7
    subst u
    exact checked_7 v f g h
  · have ue : u=(8 : Fin 19) := Fin.ext h8
    subst u
    exact checked_8 v f g h
  · have ue : u=(9 : Fin 19) := Fin.ext h9
    subst u
    exact checked_9 v f g h
  · have ue : u=(10 : Fin 19) := Fin.ext h10
    subst u
    exact checked_10 v f g h
  · have ue : u=(11 : Fin 19) := Fin.ext h11
    subst u
    exact checked_11 v f g h
  · have ue : u=(12 : Fin 19) := Fin.ext h12
    subst u
    exact checked_12 v f g h
  · have ue : u=(13 : Fin 19) := Fin.ext h13
    subst u
    exact checked_13 v f g h
  · have ue : u=(14 : Fin 19) := Fin.ext h14
    subst u
    exact checked_14 v f g h
  · have ue : u=(15 : Fin 19) := Fin.ext h15
    subst u
    exact checked_15 v f g h
  · have ue : u=(16 : Fin 19) := Fin.ext h16
    subst u
    exact checked_16 v f g h
  · have ue : u=(17 : Fin 19) := Fin.ext h17
    subst u
    exact checked_17 v f g h
  · have ue : u=(18 : Fin 19) := Fin.ext h18
    subst u
    exact checked_18 v f g h

#print axioms inverse_next_eleven
end W20ScalarT240.Terminal78NextElevenExcluded
