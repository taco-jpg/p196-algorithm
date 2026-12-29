import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69OneZeroNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,0,9] a.val).take 5
def row71 (a b : Fin 2) : List Nat :=
  (step 70 (row70 a) b.val).take 5
def row72 (a b c : Fin 2) : List Nat :=
  (step 71 (row71 a b) c.val).take 5
def row73 (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 a b c) d.val).take 4

def late74 (q : List Nat) (e : Fin 2) : List Nat :=
  (step 73 q e.val).take 4
def late75 (q : List Nat) (e f : Fin 2) : List Nat :=
  (step 74 (late74 q e) f.val).take 4
def late76 (q : List Nat) (e f g : Fin 2) : List Nat :=
  (step 75 (late75 q e f) g.val).take 4
def late77 (q : List Nat) (e f g h : Fin 2) : List Nat :=
  (step 76 (late76 q e f g) h.val).take 3
def late78 (q : List Nat) (e f g h i : Fin 2) : List Nat :=
  (step 77 (late77 q e f g h) i.val).take 3
def late79 (q : List Nat) (e f g h i j : Fin 2) : List Nat :=
  (step 78 (late78 q e f g h i) j.val).take 3
def late80 (q : List Nat) (e f g h i j k : Fin 2) : List Nat :=
  (step 79 (late79 q e f g h i j) k.val).take 3

/-- The new fifth source coefficient is retained through all four actual cuts. -/
theorem early_cases (a b c d : Fin 2) :
    (a.val=0 ∧ c.val=0 ∧ row73 a b c d=[11,12,14,15]) ∨
    (a.val=0 ∧ c.val=1 ∧ row73 a b c d=[11,12,15,16+d.val]) ∨
    (a.val=1 ∧ row73 a b c d=[11,12,17,9+2*b.val+c.val]) := by
  revert a b c d
  decide +kernel

private def LaterGate (q : List Nat) (e f g h i j k : Fin 2) : Prop :=
  ((late75 q e f).getD 2 0+((late75 q e f).getD 3 0+g.val)/10)/10=1 →
  (late78 q e f g h i).getD 0 0=7 →
  ((late80 q e f g h i j k).take 2=[17,3] ∨
    (late80 q e f g h i j k).take 2=[17,12]) →
  (late80 q e f g h i j k).getD 2 0∈[1,6,10,15] → False

/-- Only the two new third15 source rows are checked. -/
private theorem fifteen_sixteen : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,15,16] e f g h i j k := by
  unfold LaterGate
  decide +kernel

private theorem fifteen_seventeen : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,15,17] e f g h i j k := by
  unfold LaterGate
  decide +kernel

/-- The four new third17 rows retain every later cut separately. -/
private theorem seventeen_nine : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,17,9] e f g h i j k := by
  unfold LaterGate
  decide +kernel

private theorem seventeen_ten : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,17,10] e f g h i j k := by
  unfold LaterGate
  decide +kernel

private theorem seventeen_eleven : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,17,11] e f g h i j k := by
  unfold LaterGate
  decide +kernel

private theorem seventeen_twelve : ∀ e f g h i j k : Fin 2,
    LaterGate [11,12,17,12] e f g h i j k := by
  unfold LaterGate
  decide +kernel

theorem late_selection (a b c d e f g h i j k : Fin 2)
    (cut75 : ((late75 (row73 a b c d) e f).getD 2 0+
      ((late75 (row73 a b c d) e f).getD 3 0+g.val)/10)/10=1)
    (head78 : (late78 (row73 a b c d) e f g h i).getD 0 0=7)
    (pair : (late80 (row73 a b c d) e f g h i j k).take 2=[17,3] ∨
      (late80 (row73 a b c d) e f g h i j k).take 2=[17,12])
    (third : (late80 (row73 a b c d) e f g h i j k).getD 2 0∈[1,6,10,15]) :
    a.val=0 ∧ c.val=0 ∧ row73 a b c d=[11,12,14,15] := by
  rcases early_cases a b c d with first | second | third_case
  · exact first
  · have bad : LaterGate (row73 a b c d) e f g h i j k := by
      rw [second.2.2]
      have hd : d.val=0 ∨ d.val=1 := by have bound := d.isLt; omega
      rcases hd with hd | hd
      · simpa only [hd] using fifteen_sixteen e f g h i j k
      · simpa only [hd] using fifteen_seventeen e f g h i j k
    exact False.elim (bad cut75 head78 pair third)
  · have bad : LaterGate (row73 a b c d) e f g h i j k := by
      rw [third_case.2]
      have hb : b.val=0 ∨ b.val=1 := by have bound := b.isLt; omega
      have hc : c.val=0 ∨ c.val=1 := by have bound := c.isLt; omega
      rcases hb with hb | hb
      · rcases hc with hc | hc
        · simpa only [hb,hc] using seventeen_nine e f g h i j k
        · simpa only [hb,hc] using seventeen_ten e f g h i j k
      · rcases hc with hc | hc
        · simpa only [hb,hc] using seventeen_eleven e f g h i j k
        · simpa only [hb,hc] using seventeen_twelve e f g h i j k
    exact False.elim (bad cut75 head78 pair third)

#print axioms early_cases
#print axioms late_selection
end W20ScalarT240.Terminal69OneZeroNineClosed
