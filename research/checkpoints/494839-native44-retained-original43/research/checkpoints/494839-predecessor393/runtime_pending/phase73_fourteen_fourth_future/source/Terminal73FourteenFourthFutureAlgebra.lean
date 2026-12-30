import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73FourteenFourthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,14,w.val] a.val).take 4
def row75 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 w a) b.val).take 4
def row76 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 w a b) c.val).take 4
def row77 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 w a b c) d.val).take 3
def row78 (w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 w a b c d) e.val).take 3
def row79 (w : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 w a b c d e) f.val).take 3
def row80 (w : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 w a b c d e f) g.val).take 3

def Selected (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  w.val=8 ∧ a.val=1 ∧ c.val=1 ∧ e.val=0 ∧ g.val=0 ∧
  row74 w a=[4,6,9,18] ∧ row75 w a b=[10,10,16,8] ∧
  row76 w a b c=[1,2,13,18] ∧ row77 w a b c d=[3,6,13] ∧
  row78 w a b c d e=[7,13,6] ∧ row79 w a b c d e f=[8,11,10] ∧
  row80 w a b c d e f g=[17,3,1]

private def Gate (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  5≤w.val → w.val≤14 →
  ((row75 w a b).getD 2 0+((row75 w a b).getD 3 0+c.val)/10)/10=1 →
  ((row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]) →
  (row80 w a b c d e f g).getD 2 0∈[1,6,10,15] →
  Selected w a b c d e f g

private theorem checked_0 : ∀ a b c d e f g : Fin 2,
    Gate 0 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_1 : ∀ a b c d e f g : Fin 2,
    Gate 1 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_2 : ∀ a b c d e f g : Fin 2,
    Gate 2 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3 : ∀ a b c d e f g : Fin 2,
    Gate 3 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4 : ∀ a b c d e f g : Fin 2,
    Gate 4 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_5 : ∀ a b c d e f g : Fin 2,
    Gate 5 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_6 : ∀ a b c d e f g : Fin 2,
    Gate 6 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_7 : ∀ a b c d e f g : Fin 2,
    Gate 7 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8 : ∀ a b c d e f g : Fin 2,
    Gate 8 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9 : ∀ a b c d e f g : Fin 2,
    Gate 9 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_10 : ∀ a b c d e f g : Fin 2,
    Gate 10 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_11 : ∀ a b c d e f g : Fin 2,
    Gate 11 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_12 : ∀ a b c d e f g : Fin 2,
    Gate 12 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_13 : ∀ a b c d e f g : Fin 2,
    Gate 13 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_14 : ∀ a b c d e f g : Fin 2,
    Gate 14 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_15 : ∀ a b c d e f g : Fin 2,
    Gate 15 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_16 : ∀ a b c d e f g : Fin 2,
    Gate 16 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_17 : ∀ a b c d e f g : Fin 2,
    Gate 17 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_18 : ∀ a b c d e f g : Fin 2,
    Gate 18 a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem fin19_cases (w : Fin 19) :
    w=(0 : Fin 19) ∨ w=(1 : Fin 19) ∨ w=(2 : Fin 19) ∨ w=(3 : Fin 19) ∨ w=(4 : Fin 19) ∨ w=(5 : Fin 19) ∨ w=(6 : Fin 19) ∨ w=(7 : Fin 19) ∨ w=(8 : Fin 19) ∨ w=(9 : Fin 19) ∨ w=(10 : Fin 19) ∨ w=(11 : Fin 19) ∨ w=(12 : Fin 19) ∨ w=(13 : Fin 19) ∨ w=(14 : Fin 19) ∨ w=(15 : Fin 19) ∨ w=(16 : Fin 19) ∨ w=(17 : Fin 19) ∨ w=(18 : Fin 19) := by
  revert w
  decide +kernel

theorem boundary_selection (w : Fin 19) (a b c d e f g : Fin 2)
    (lower : 5≤w.val) (upper : w.val≤14)
    (cut75 : ((row75 w a b).getD 2 0+
      ((row75 w a b).getD 3 0+c.val)/10)/10=1)
    (pair : (row80 w a b c d e f g).take 2=[17,3] ∨
      (row80 w a b c d e f g).take 2=[17,12])
    (third : (row80 w a b c d e f g).getD 2 0∈[1,6,10,15]) :
    Selected w a b c d e f g := by
  rcases fin19_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_0 a b c d e f g lower upper cut75 pair third
  · exact checked_1 a b c d e f g lower upper cut75 pair third
  · exact checked_2 a b c d e f g lower upper cut75 pair third
  · exact checked_3 a b c d e f g lower upper cut75 pair third
  · exact checked_4 a b c d e f g lower upper cut75 pair third
  · exact checked_5 a b c d e f g lower upper cut75 pair third
  · exact checked_6 a b c d e f g lower upper cut75 pair third
  · exact checked_7 a b c d e f g lower upper cut75 pair third
  · exact checked_8 a b c d e f g lower upper cut75 pair third
  · exact checked_9 a b c d e f g lower upper cut75 pair third
  · exact checked_10 a b c d e f g lower upper cut75 pair third
  · exact checked_11 a b c d e f g lower upper cut75 pair third
  · exact checked_12 a b c d e f g lower upper cut75 pair third
  · exact checked_13 a b c d e f g lower upper cut75 pair third
  · exact checked_14 a b c d e f g lower upper cut75 pair third
  · exact checked_15 a b c d e f g lower upper cut75 pair third
  · exact checked_16 a b c d e f g lower upper cut75 pair third
  · exact checked_17 a b c d e f g lower upper cut75 pair third
  · exact checked_18 a b c d e f g lower upper cut75 pair third

#print axioms boundary_selection
end W20ScalarT240.Terminal73FourteenFourthFuture
