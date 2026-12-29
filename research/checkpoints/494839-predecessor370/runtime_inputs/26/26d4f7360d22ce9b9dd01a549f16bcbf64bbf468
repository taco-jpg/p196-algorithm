import P196.W20ScalarT240.Terminal57SevenFourSmallFifthAlgebra

namespace W20ScalarT240.Terminal56SixTwelveFiveLowClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source53 (y : Fin 19) : List Nat := [12,10,5,6,6,5,y.val]
def early54 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 (source53 y) a.val).take 7
def early55 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (early54 y a) b.val).take 7
def early56 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (early55 y a b) c.val).take 7
def early57 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (early56 y a b c) d.val).take 6

def EarlySelection (y a c d : Nat) (q54 q55 q56 q57 : List Nat) : Prop :=
  ((y=4 ∧ a=0 ∧ q54=[5,1,11,12,12,10,8]) ∨
   (y=8 ∧ a=1 ∧ q54=[5,1,11,12,12,10,17])) ∧
  c=1 ∧ d=1 ∧ q55=[7,6,3,5,6,4,9] ∧
  q56=[14,12,6,10,12,9,9] ∧ q57=[8,9,7,4,3,0]

private noncomputable instance (y a c d : Nat) (q54 q55 q56 q57 : List Nat) :
    Decidable (EarlySelection y a c d q54 q55 q56 q57) := by
  unfold EarlySelection
  infer_instance

private def EarlyGate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=0 →
  ((early55 y a b).getD 6 0+c.val)/10=1 →
  ((early56 y a b c).getD 6 0+d.val)/10=1 →
  EarlySelection y.val a.val c.val d.val
    (early54 y a) (early55 y a b) (early56 y a b c) (early57 y a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyGate y a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_0 : ∀ a b c d : Fin 2,
    EarlyGate 0 a b c d := by decide +kernel

private theorem early_1 : ∀ a b c d : Fin 2,
    EarlyGate 1 a b c d := by decide +kernel

private theorem early_2 : ∀ a b c d : Fin 2,
    EarlyGate 2 a b c d := by decide +kernel

private theorem early_3 : ∀ a b c d : Fin 2,
    EarlyGate 3 a b c d := by decide +kernel

private theorem early_4 : ∀ a b c d : Fin 2,
    EarlyGate 4 a b c d := by decide +kernel

private theorem early_5 : ∀ a b c d : Fin 2,
    EarlyGate 5 a b c d := by decide +kernel

private theorem early_6 : ∀ a b c d : Fin 2,
    EarlyGate 6 a b c d := by decide +kernel

private theorem early_7 : ∀ a b c d : Fin 2,
    EarlyGate 7 a b c d := by decide +kernel

private theorem early_8 : ∀ a b c d : Fin 2,
    EarlyGate 8 a b c d := by decide +kernel

private theorem early_9 : ∀ a b c d : Fin 2,
    EarlyGate 9 a b c d := by decide +kernel

private theorem early_10 : ∀ a b c d : Fin 2,
    EarlyGate 10 a b c d := by decide +kernel

private theorem early_11 : ∀ a b c d : Fin 2,
    EarlyGate 11 a b c d := by decide +kernel

private theorem early_12 : ∀ a b c d : Fin 2,
    EarlyGate 12 a b c d := by decide +kernel

private theorem early_13 : ∀ a b c d : Fin 2,
    EarlyGate 13 a b c d := by decide +kernel

private theorem early_14 : ∀ a b c d : Fin 2,
    EarlyGate 14 a b c d := by decide +kernel

private theorem early_15 : ∀ a b c d : Fin 2,
    EarlyGate 15 a b c d := by decide +kernel

private theorem early_16 : ∀ a b c d : Fin 2,
    EarlyGate 16 a b c d := by decide +kernel

private theorem early_17 : ∀ a b c d : Fin 2,
    EarlyGate 17 a b c d := by decide +kernel

private theorem early_18 : ∀ a b c d : Fin 2,
    EarlyGate 18 a b c d := by decide +kernel

/-- The new seventh-column implication keeps the four source inlets separate.
Each of the19 source cells has only16 local bit assignments. -/
theorem early_certificate (y : Fin 19) (a b c d : Fin 2)
    (h53 : (y.val+a.val)/10=0)
    (h55 : ((early55 y a b).getD 6 0+c.val)/10=1)
    (h56 : ((early56 y a b c).getD 6 0+d.val)/10=1) :
    EarlySelection y.val a.val c.val d.val
      (early54 y a) (early55 y a b) (early56 y a b c) (early57 y a b c d) := by
  have hy : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · have ey : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact early_0 a b c d h53 h55 h56
  · have ey : y=(1 : Fin 19) := Fin.ext hy
    subst y
    exact early_1 a b c d h53 h55 h56
  · have ey : y=(2 : Fin 19) := Fin.ext hy
    subst y
    exact early_2 a b c d h53 h55 h56
  · have ey : y=(3 : Fin 19) := Fin.ext hy
    subst y
    exact early_3 a b c d h53 h55 h56
  · have ey : y=(4 : Fin 19) := Fin.ext hy
    subst y
    exact early_4 a b c d h53 h55 h56
  · have ey : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact early_5 a b c d h53 h55 h56
  · have ey : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact early_6 a b c d h53 h55 h56
  · have ey : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact early_7 a b c d h53 h55 h56
  · have ey : y=(8 : Fin 19) := Fin.ext hy
    subst y
    exact early_8 a b c d h53 h55 h56
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact early_9 a b c d h53 h55 h56
  · have ey : y=(10 : Fin 19) := Fin.ext hy
    subst y
    exact early_10 a b c d h53 h55 h56
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact early_11 a b c d h53 h55 h56
  · have ey : y=(12 : Fin 19) := Fin.ext hy
    subst y
    exact early_12 a b c d h53 h55 h56
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact early_13 a b c d h53 h55 h56
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact early_14 a b c d h53 h55 h56
  · have ey : y=(15 : Fin 19) := Fin.ext hy
    subst y
    exact early_15 a b c d h53 h55 h56
  · have ey : y=(16 : Fin 19) := Fin.ext hy
    subst y
    exact early_16 a b c d h53 h55 h56
  · have ey : y=(17 : Fin 19) := Fin.ext hy
    subst y
    exact early_17 a b c d h53 h55 h56
  · have ey : y=(18 : Fin 19) := Fin.ext hy
    subst y
    exact early_18 a b c d h53 h55 h56

def late58 (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,4,3,0] a.val).take 6
def late59 (a b : Fin 2) : List Nat :=
  (step 58 (late58 a) b.val).take 6

private theorem late_checked : ∀ a b : Fin 2,
    late58 a=[16,18,14,8,6,a.val] ∧
    late59 a b=[15,16,14,13,14,6+a.val] := by
  decide +kernel

theorem late_rows (a b : Fin 2) :
    late58 a=[16,18,14,8,6,a.val] ∧
    late59 a b=[15,16,14,13,14,6+a.val] :=
  late_checked a b

theorem late_cut_zero (u h : Nat) (hu : u≤1) (hh : h≤1) :
    (6+u+h)/10=0 := by
  omega

/-- Only the existing fifth3 arm is projected; its actual59 inlet is retained. -/
theorem three_cut59_one (a c d e : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Terminal57SevenFourSmallFifth.Profile 3 a c d e q58 q59 q60 q61) :
    c=1 := by
  rcases p with ⟨_,_,hc,_,_⟩ | ⟨bad,_,_,_⟩ | ⟨bad,_,_,_⟩ |
    ⟨bad,_,_,_,_⟩ | ⟨bad,_,_,_,_⟩
  · exact hc
  · cases bad
  · cases bad
  · cases bad
  · cases bad

theorem source_low_data (x a c d Z : Nat)
    (p : Terminal57SevenFourSmallFifth.SourceProfile x a c d Z)
    (hx : x=5) (ha : a=0) : c=1 ∧ d=1 ∧ Z=3 := by
  subst x
  subst a
  rcases p with ⟨_,_,hc,hd,hZ⟩ | ⟨_,bad,_,_⟩ | ⟨bad,_,_,_⟩
  · exact ⟨hc,hd,hZ⟩
  · cases bad
  · cases bad

#print axioms early_certificate
#print axioms late_rows
#print axioms late_cut_zero
#print axioms three_cut59_one
#print axioms source_low_data

end W20ScalarT240.Terminal56SixTwelveFiveLowClosed
