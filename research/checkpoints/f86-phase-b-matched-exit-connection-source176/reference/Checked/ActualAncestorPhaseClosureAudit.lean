import ActualAncestorPhaseClosure
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.NineMatchedAncestorPorts P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false

example
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (hMatch : Matched A V i base) :
    CarryTransfer base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2))) (P (i + 1)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = base + nextBase) ∨
     (LowerMismatch A V (i + 1) ∧ P (i + 1) + 1 = base) ∨
     (UpperMismatch A V (i + 1) ∧ P (i + 1) = base + 10)) := same_matched_ancestor_phase_step A P V i base hA hi hGrowA hAP hBase hMatch

example
    (A P : Nat → Nat) (V i base : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hBase : base ≤ 9) (hMatch : (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) :
    (((A (i + 1)) + base = (P (i + 1)) + 9 * (carry A (V - (i + 1))) ∧ (carry A (i + 2)) = (carry A (V - (i + 1)))) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 1 ∧ (carry A (V - (i + 1))) = 0 ∧ (carry A (V - (i + 2))) = 0 ∧ (carry A (i + 2)) = 1 ∧ (P (i + 1)) + 1 = base) ∨
  ((A (i + 1)) = 9 ∧ (carry A (V - i)) = 0 ∧ (carry A (V - (i + 1))) = 1 ∧ (carry A (V - (i + 2))) = 1 ∧ (carry A (i + 2)) = 0 ∧ (P (i + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (A (i + 1) = nextBase + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ P (i + 1) = base + nextBase) ∨
     ((A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 1 ∧ carry A (V - (i + 1)) = 0) ∧ P (i + 1) + 1 = base) ∨
     ((A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 0 ∧ carry A (V - (i + 1)) = 1) ∧ P (i + 1) = base + 10)) := same_matched_ancestor_phase_step A P V i base hA hi hGrowA hAP hBase hMatch

#print axioms same_matched_ancestor_phase_step

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hLower : LowerMismatch A V i) :
    carry A (V - (i + 1)) = 0 ∧
    ((∃ nextBase, nextBase ≤ 8 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = nextBase + 10) ∨
     (LowerMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 0)) := same_lower_ancestor_phase_step A P V i hA hi hGrowA hAP hLower

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hLower : (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0)) :
    carry A (V - (i + 1)) = 0 ∧
    ((∃ nextBase, nextBase ≤ 8 ∧ (A (i + 1) = nextBase + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ P (i + 1) = nextBase + 10) ∨
     ((A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 1 ∧ carry A (V - (i + 1)) = 0) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 0)) := same_lower_ancestor_phase_step A P V i hA hi hGrowA hAP hLower

#print axioms same_lower_ancestor_phase_step

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hUpper : UpperMismatch A V i) :
    carry A (V - (i + 1)) = 1 ∧
    ((∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) + 1 = nextBase) ∨
     (UpperMismatch A V (i + 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 1)) := same_upper_ancestor_phase_step A P V i hA hi hGrowA hAP hUpper

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hUpper : (A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1)) :
    carry A (V - (i + 1)) = 1 ∧
    ((∃ nextBase, 1 ≤ nextBase ∧ nextBase ≤ 9 ∧ (A (i + 1) = nextBase + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1))) ∧ P (i + 1) + 1 = nextBase) ∨
     ((A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 0 ∧ carry A (V - (i + 1)) = 1) ∧ P (i + 1) = 9 ∧ carry A (V - (i + 2)) = 1)) := same_upper_ancestor_phase_step A P V i hA hi hGrowA hAP hUpper

#print axioms same_upper_ancestor_phase_step

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : AncestorPhase A V i) : AncestorPhase A V (i + 1) := same_ancestor_phase_successor A P V i hA hi hGrowA hAP hPhase

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hi : i + 1 < V) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : ((∃ base, base ≤ 9 ∧ (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) ∨ (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0) ∨ (A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1))) : ((∃ base, base ≤ 9 ∧ (A (i + 1) = base + 9 * carry A (V - (i + 1)) ∧
  carry A ((i + 1) + 1) = carry A (V - (i + 1)))) ∨ (A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 1 ∧ carry A (V - (i + 1)) = 0) ∨ (A (i + 1) = 9 ∧ carry A ((i + 1) + 1) = 0 ∧ carry A (V - (i + 1)) = 1)) := same_ancestor_phase_successor A P V i hA hi hGrowA hAP hPhase

#print axioms same_ancestor_phase_successor

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : AncestorPhase A V i) :
    ∀ j, i ≤ j → j < V → AncestorPhase A V j := same_ancestor_phase_propagates A P V i hA hGrowA hAP hPhase

example
    (A P : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPhase : ((∃ base, base ≤ 9 ∧ (A i = base + 9 * carry A (V - i) ∧
  carry A (i + 1) = carry A (V - i))) ∨ (A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0) ∨ (A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1))) :
    ∀ j, i ≤ j → j < V → ((∃ base, base ≤ 9 ∧ (A j = base + 9 * carry A (V - j) ∧
  carry A (j + 1) = carry A (V - j))) ∨ (A j = 9 ∧ carry A (j + 1) = 1 ∧ carry A (V - j) = 0) ∨ (A j = 9 ∧ carry A (j + 1) = 0 ∧ carry A (V - j) = 1)) := same_ancestor_phase_propagates A P V i hA hGrowA hAP hPhase

#print axioms same_ancestor_phase_propagates

example
    (A : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1) (hHead : A 0 ≤ 9)
    (hPhase : AncestorPhase A V (V - 1)) :
    LowerMismatch A V (V - 1) ∧ A 0 = 9 ∧ carry A (V - 1) = 1 := same_terminal_ancestor_phase A V hA hGrowA hHead hPhase

example
    (A : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hGrowA : carry A V = 1) (hHead : A 0 ≤ 9)
    (hPhase : ((∃ base, base ≤ 9 ∧ (A (V - 1) = base + 9 * carry A (V - (V - 1)) ∧
  carry A ((V - 1) + 1) = carry A (V - (V - 1)))) ∨ (A (V - 1) = 9 ∧ carry A ((V - 1) + 1) = 1 ∧ carry A (V - (V - 1)) = 0) ∨ (A (V - 1) = 9 ∧ carry A ((V - 1) + 1) = 0 ∧ carry A (V - (V - 1)) = 1))) :
    (A (V - 1) = 9 ∧ carry A ((V - 1) + 1) = 1 ∧ carry A (V - (V - 1)) = 0) ∧ A 0 = 9 ∧ carry A (V - 1) = 1 := same_terminal_ancestor_phase A V hA hGrowA hHead hPhase

#print axioms same_terminal_ancestor_phase

