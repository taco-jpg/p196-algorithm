import P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTenClosedAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ninth18 (z a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,15,z] a).take 9
def ninth19 (z a b : Nat) : List Nat := (step 18 (ninth18 z a) b).take 9
def ninth20 (z a b c : Nat) : List Nat := (step 19 (ninth19 z a b) c).take 9
def ninth21 (z a b c d : Nat) : List Nat := (step 20 (ninth20 z a b c) d).take 8

def NinthCases (z a c t e : Nat) : Prop :=
  ((z=2 ∧ a=1) ∨ (z=7 ∧ a=0)) ∧ c=1 ∧ t=9 ∧ e=1

private noncomputable instance (z a c t e : Nat) : Decidable (NinthCases z a c t e) := by
  unfold NinthCases
  infer_instance

private theorem ninth_0 : ∀ a b c d e : Fin 2,
    (0+a.val)/10=0 →
    ((ninth19 0 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 0 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 0 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 0 a.val c.val ((ninth21 0 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_1 : ∀ a b c d e : Fin 2,
    (1+a.val)/10=0 →
    ((ninth19 1 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 1 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 1 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 1 a.val c.val ((ninth21 1 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_2 : ∀ a b c d e : Fin 2,
    (2+a.val)/10=0 →
    ((ninth19 2 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 2 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 2 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 2 a.val c.val ((ninth21 2 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_3 : ∀ a b c d e : Fin 2,
    (3+a.val)/10=0 →
    ((ninth19 3 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 3 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 3 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 3 a.val c.val ((ninth21 3 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_4 : ∀ a b c d e : Fin 2,
    (4+a.val)/10=0 →
    ((ninth19 4 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 4 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 4 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 4 a.val c.val ((ninth21 4 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_5 : ∀ a b c d e : Fin 2,
    (5+a.val)/10=0 →
    ((ninth19 5 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 5 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 5 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 5 a.val c.val ((ninth21 5 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_6 : ∀ a b c d e : Fin 2,
    (6+a.val)/10=0 →
    ((ninth19 6 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 6 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 6 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 6 a.val c.val ((ninth21 6 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_7 : ∀ a b c d e : Fin 2,
    (7+a.val)/10=0 →
    ((ninth19 7 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 7 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 7 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 7 a.val c.val ((ninth21 7 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_8 : ∀ a b c d e : Fin 2,
    (8+a.val)/10=0 →
    ((ninth19 8 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 8 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 8 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 8 a.val c.val ((ninth21 8 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem ninth_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=0 →
    ((ninth19 9 a.val b.val).getD 8 0+c.val)/10=0 →
    ((ninth20 9 a.val b.val c.val).getD 8 0+d.val)/10=1 →
    ((ninth21 9 a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
    NinthCases 9 a.val c.val ((ninth21 9 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

theorem ninth_certificate (z : Fin 19) (a b c d e : Fin 2)
    (gate17 : (z.val+a.val)/10=0)
    (gate19 : ((ninth19 z.val a.val b.val).getD 8 0+c.val)/10=0)
    (gate20 : ((ninth20 z.val a.val b.val c.val).getD 8 0+d.val)/10=1)
    (gate21 : ((ninth21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1) :
    NinthCases z.val a.val c.val
      ((ninth21 z.val a.val b.val c.val d.val).getD 7 0) e.val := by
  have zz : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using ninth_0 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_1 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_2 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_3 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_4 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_5 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_6 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_7 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_8 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)
  · simpa only [hz] using ninth_9 a b c d e
      (by simpa only [hz] using gate17)
      (by simpa only [hz] using gate19)
      (by simpa only [hz] using gate20)
      (by simpa only [hz] using gate21)

private theorem ninth_exit_cells : ∀ b d : Fin 2,
    ninth21 2 1 b.val 1 d.val=[9,5,13,7,8,6,2,9] ∧
    ninth21 7 0 b.val 1 d.val=[9,5,13,7,8,6,2,9] := by
  decide +kernel

theorem ninth_exit (z : Fin 19) (a b c d e : Fin 2)
    (selected : NinthCases z.val a.val c.val
      ((ninth21 z.val a.val b.val c.val d.val).getD 7 0) e.val) :
    ninth21 z.val a.val b.val c.val d.val=[9,5,13,7,8,6,2,9] := by
  have cc:=selected.2.1
  rcases selected.1 with h | h
  · simpa only [h.1,h.2,cc] using (ninth_exit_cells b d).1
  · simpa only [h.1,h.2,cc] using (ninth_exit_cells b d).2

def obstruction22 : List Nat :=
  (step 21 [9,5,13,7,8,6,2,9] 1).take 8

theorem obstruction22_row :
    obstruction22=[18,11,6,15,16,12,5,9] := by
  decide +kernel

theorem obstruction23_lower : ∀ b : Fin 2,
    14≤((step 22 obstruction22 b.val).take 8).getD 7 0 := by
  decide +kernel

theorem source_remaining (y a c x e : Nat)
    (selected : Terminal13SevenTenThirteenNineHighEarly.SourceCases y a c x e)
    (safe10 : x≠10) (safe15 : x≠15) :
    a=1 ∧ x=14 ∧ e=0 ∧ ((y=11 ∧ c=0) ∨ (y=13 ∧ c=1)) := by
  rcases selected with h | h | h | h | h | h
  · omega
  · omega
  · exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2,Or.inl ⟨h.1,h.2.2.1⟩⟩
  · exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2,Or.inr ⟨h.1,h.2.2.1⟩⟩
  · omega
  · omega

#print axioms ninth_certificate
#print axioms ninth_exit
#print axioms obstruction22_row
#print axioms obstruction23_lower
#print axioms source_remaining
end W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosed
