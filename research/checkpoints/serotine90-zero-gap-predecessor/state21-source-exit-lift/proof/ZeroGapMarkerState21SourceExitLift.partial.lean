import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

/-!
Lift the SAME first state-21 exit through the two actual growth predecessors.
The source-nine exit retains its actual distinct carry choices.
This draft adds scalar algebra, not a finite-state or predecessor census.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift

open DecimalDigits FoldedDecimal
open ZeroGapMarkerState21NineStrip (State21Ports)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Necessary source fibres. r is the previous source residue, G the
current first-growth coefficient, B the current source coefficient, and
a,b,d are the actual incoming-low, outgoing-high, and outgoing-low carries. -/
def SourceExitSupport (r G B a b d : Nat) : Prop :=
  (r = 4 ∧ G = 4 ∧
    ((B = 0 ∧ b = 0 ∧ d = 0) ∨
      (B = 9 ∧ a = 1 ∧ b = 1 ∧ d = 1))) ∨
  (r = 4 ∧ G = 7 ∧
    ((B = 3 ∧ b = 0 ∧ d = 0) ∨
      (B = 12 ∧ b = 1 ∧ d = 1))) ∨
  (r = 4 ∧ G = 8 ∧
    ((B = 4 ∧ b = 0 ∧ d = 0) ∨
      (B = 13 ∧ b = 1 ∧ d = 1))) ∨
  (r = 5 ∧ G = 4 ∧ B = 9 ∧ a = 1 ∧ b = 0 ∧ d = 1) ∨
  (r = 5 ∧ G = 7 ∧
    ((B = 2 ∧ b = 0 ∧ d = 0) ∨
      (B = 11 ∧ b = 1 ∧ d = 1))) ∨
  (r = 5 ∧ G = 8 ∧
    ((B = 3 ∧ b = 0 ∧ d = 0) ∨
      (B = 12 ∧ b = 1 ∧ d = 1)))

/-- Necessary fibres of the reduced actual growth equation.
The accepted non-nine reset identifies d=b only after excluding B=9. -/
theorem source_exit_lift
    (r G B a b d s : Nat)
    (hr : r = 4 ∨ r = 5) (hG : G = 4 ∨ G = 7 ∨ G = 8)
    (hB : B ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hd : d ≤ 1) (hs : s ≤ 1)
    (hlo : d = (B+a)/10) (hhi : b = (B+s)/10)
    (he : G+10*d = B+r+b) :
    SourceExitSupport r G B a b d := by
  have hreset : B = 9 ∨ d = b := by
    by_cases h9 : B = 9
    · exact Or.inl h9
    · right
      have hquot : (B+a)/10 = (B+s)/10 := by
        by_cases hsame : (B+a)/10 = (B+s)/10
        · exact hsame
        · exact False.elim (h9
            ((IncomingCarry.column_transfer_ne_iff B a s hB ha hs).mp hsame).2)
      exact hlo.trans (hquot.trans hhi.symm)
  rcases hr with hr4 | hr5
  · subst r
    rcases hG with hG4 | hG7 | hG8
    · subst G
      exact Or.inl ⟨rfl, rfl, by omega⟩
    · subst G
      exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)
    · subst G
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
  · subst r
    rcases hG with hG4 | hG7 | hG8
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))))
    · subst G
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))))

#print axioms source_exit_lift

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift
