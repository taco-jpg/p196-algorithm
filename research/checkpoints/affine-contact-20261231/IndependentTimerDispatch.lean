import MultiwallVariableRecharge

/-! SOURCE_ONLY / NOT COMPILED. Independent asynchronous depletion.
The original thick theorem supplies every physical edge, safety, and the
true center. No new assumption about the growth calendar is introduced. -/
namespace Fusion196.AsyncTimer.Dispatch
open Agent107.FoldedTransducer
open Fusion196.MultiwallTimerData (seed)
open Fusion196.MultiwallVariableRecharge (SafeWord SafePath thick append)
set_option autoImplicit false
set_option warningAsError true

theorem seed_safe (m a n b : Nat) : SafeWord (seed m a n b) := by
  refine ⟨10, ?_, by decide, by decide⟩
  simp [seed, Fusion196.MultiwallRecharge.P0]

theorem thick_repeat_independent (k u v a b : Nat) :
    SafePath (24*k)
      (seed (15+u) (6*k+13+a) (15+v) (3*k+7+b))
      (seed (15+u+6*k) (13+a) (15+v+6*k) (7+b)) := by
  induction k generalizing u v with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact SafePath.nil _ (seed_safe _ _ _ _)
  | succ k ih =>
    have first := thick u (6*k+a) v (3*k+b)
    have later := ih (u+6) (v+6)
    rw [show 19+(6*k+a)=6*(k+1)+13+a by omega,
        show 10+(3*k+b)=3*(k+1)+7+b by omega,
        show 21+u=15+(u+6) by omega,
        show 21+v=15+(v+6) by omega,
        show 13+(6*k+a)=6*k+13+a by omega,
        show 7+(3*k+b)=3*k+7+b by omega] at first
    have h := append first later
    rw [show 24+24*k=24*(k+1) by omega,
        show 15+(u+6)+6*k=15+u+6*(k+1) by omega,
        show 15+(v+6)+6*k=15+v+6*(k+1) by omega] at h
    exact h

def HighFace (H Z : Nat) : Prop := 13 ≤ H ∧ H < 19 ∧ 7 ≤ Z
def ZeroFace (H Z : Nat) : Prop := 19 ≤ H ∧ 7 ≤ Z ∧ Z < 10

theorem faces_disjoint (H Z : Nat) : ¬ (HighFace H Z ∧ ZeroFace H Z) := by
  unfold HighFace ZeroFace
  omega

theorem dispatch (u v H Z : Nat) (hH : 13 ≤ H) (hZ : 7 ≤ Z) :
    ∃ k H' Z' : Nat,
      H = 6*k+H' ∧ Z = 3*k+Z' ∧
      (HighFace H' Z' ∨ ZeroFace H' Z') ∧
      SafePath (24*k)
        (seed (15+u) H (15+v) Z)
        (seed (15+u+6*k) H' (15+v+6*k) Z') := by
  let a := (H-13)/6
  let b := (Z-7)/3
  let k := min a b
  let H' := H-6*k
  let Z' := Z-3*k
  have ha : 6*a ≤ H-13 := by dsimp [a]; omega
  have hb : 3*b ≤ Z-7 := by dsimp [b]; omega
  have hka : k ≤ a := Nat.min_le_left _ _
  have hkb : k ≤ b := Nat.min_le_right _ _
  have h1 : H = 6*k+H' := by dsimp [H']; omega
  have h2 : Z = 3*k+Z' := by dsimp [Z']; omega
  have h3 : 13 ≤ H' := by omega
  have h4 : 7 ≤ Z' := by omega
  refine ⟨k,H',Z',h1,h2,?_,?_⟩
  · by_cases hab : a ≤ b
    · have hk : k=a := Nat.min_eq_left hab
      have hrem : H-13 < 6*a+6 := by dsimp [a]; omega
      exact Or.inl ⟨h3,by omega,h4⟩
    · have hba : b ≤ a := by omega
      have hk : k=b := Nat.min_eq_right hba
      have hrem : Z-7 < 3*b+3 := by dsimp [b]; omega
      exact Or.inr ⟨by omega,h4,by omega⟩
  · have h := thick_repeat_independent k u v (H'-13) (Z'-7)
    rw [show 6*k+13+(H'-13)=H by omega,
        show 3*k+7+(Z'-7)=Z by omega,
        show 13+(H'-13)=H' by omega,
        show 7+(Z'-7)=Z' by omega] at h
    exact h

#print axioms thick_repeat_independent
#print axioms dispatch
end Fusion196.AsyncTimer.Dispatch
