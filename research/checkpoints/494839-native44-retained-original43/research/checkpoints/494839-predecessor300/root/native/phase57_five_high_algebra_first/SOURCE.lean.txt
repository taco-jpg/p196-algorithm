import P196.W20ScalarT240.Terminal57NineOneAlgebra

namespace W20ScalarT240.Terminal57FiveHigh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (w : Nat) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,w] a.val).take 4
def row59 (w : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 w a) b.val).take 4
def row60 (w : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 w a b) c.val).take 4
def row61 (w : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 w a b c) d.val).take 3

/-- Sixteen new exceptional-source implications. -/
private theorem exceptional : ∀ i : Fin 2, ∀ b c d : Fin 2,
    (row61 (9+5*i.val) 1 b c d).getD 2 0∈[11,12,16,17] → False := by
  decide +kernel

/-- Thirty-six new row59 transport identities; the old classifier is imported. -/
private theorem shifted59 : ∀ w : Fin 9, ∀ a b : Fin 2,
    (w.val≠4 ∨ a.val≠1) →
    row59 (w.val+10) a b=Terminal57NineOne.row59 w.val a b := by
  decide +kernel

def Selection (w a c v z : Nat) : Prop :=
  10≤w ∧ Terminal57NineOne.Selection (w-10) a c v z

theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=1)
    (middle : ((row59 w.val a b).getD 3 0+c.val)/10=0)
    (later : (row61 w.val a b c d).getD 2 0∈[11,12,16,17]) :
    Selection w.val a.val c.val ((row60 w.val a b c).getD 3 0)
      ((row61 w.val a b c d).getD 2 0) ∧
    ((row60 w.val a b c).getD 3 0=9 → d.val=0) := by
  have ab := a.isLt
  have lower : 10≤w.val := by
    by_cases h : 10≤w.val
    · exact h
    · have w9 : w.val=9 := by omega
      have a1 : a.val=1 := by omega
      have ae : a=(1 : Fin 2) := Fin.ext a1
      exact False.elim (exceptional 0 b c d (by simpa only [w9,ae] using later))
  let v : Fin 9 := ⟨w.val-10,by have wb := w.isLt; omega⟩
  have shift : v.val+10=w.val := by dsimp only [v]; omega
  have hole : v.val≠4 ∨ a.val≠1 := by
    by_cases hv : v.val=4
    · right
      intro ha
      have w14 : w.val=14 := by omega
      have ae : a=(1 : Fin 2) := Fin.ext ha
      exact exceptional 1 b c d (by simpa only [w14,ae] using later)
    · exact Or.inl hv
  have r59 : row59 w.val a b=Terminal57NineOne.row59 v.val a b := by
    simpa only [shift] using shifted59 v a b hole
  have r60 : row60 w.val a b c=Terminal57NineOne.row60 v.val a b c := by
    unfold row60 Terminal57NineOne.row60
    rw [r59]
  have r61 : row61 w.val a b c d=Terminal57NineOne.row61 v.val a b c d := by
    unfold row61 Terminal57NineOne.row61
    rw [r60]
  have oldfirst : (v.val+a.val)/10=0 := by have vb := v.isLt; omega
  have oldmiddle : ((Terminal57NineOne.row59 v.val a b).getD 3 0+c.val)/10=0 := by
    simpa only [r59] using middle
  have oldlater : (Terminal57NineOne.row61 v.val a b c d).getD 2 0∈[11,12,16,17] := by
    simpa only [r61] using later
  have legacy := Terminal57NineOne.certificate
    (⟨v.val,by have vb := v.isLt; omega⟩ : Fin 19) a b c d oldfirst oldmiddle oldlater
  refine ⟨⟨lower,?_⟩,?_⟩
  · simpa only [r60,r61] using legacy.1
  · simpa only [r60] using legacy.2

theorem selected_values (w a c v z : Nat) (h : Selection w a c v z) :
    w∈[10,11,13,15,17,18] ∧ v∈[8,9,17,18] ∧ (z=11 ∨ z=12) := by
  obtain ⟨hw,hv,hz⟩ := Terminal57NineOne.selected_values (w-10) a c v z h.2
  refine ⟨?_,hv,hz⟩
  have lower := h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw ⊢
  omega

#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal57FiveHigh
