import P196.N228Root173RefinedAlphabet.Basic
import P196.N228RootPrefix173FifthCuts.First228

namespace N228Root173Refined65Alphabet
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Remove exactly the two complete prefixes excluded by the checked
    eight-seed opening certificate and actual closing inequalities. -/
def retained (t : (Nat × Nat) × Nat) : Bool :=
  decide (¬ (t.1.1=1 ∧ t.1.2=13 ∧ t.2=18) ∧
    ¬ (t.1.1=1 ∧ t.1.2=15 ∧ t.2=5))

def allowedTriples : List ((Nat × Nat) × Nat) :=
  N228Root173RefinedAlphabet.allowedTriples.filter retained

theorem allowedTriples_eq : allowedTriples = [((1,13),5),((1,13),6),((1,13),7),((1,13),8),((1,13),14),((1,13),15),((1,13),16),((1,13),17),((1,15),6),((1,15),7),((1,15),8),((1,15),14),((1,15),15),((1,15),16),((1,15),17),((6,0),0),((6,0),1),((6,0),2),((6,0),3),((6,0),4),((6,1),3),((6,1),4),((6,1),5),((6,1),6),((6,1),7),((6,1),8),((6,1),9),((6,1),10),((6,1),11),((6,1),12),((6,1),13),((6,1),14),((6,1),15),((6,1),16),((6,1),17),((6,1),18),((6,2),0),((6,2),1),((6,2),2),((6,2),3),((6,2),4),((6,2),5),((6,2),6),((6,10),0),((6,10),1),((6,10),2),((6,10),3),((6,10),4),((6,10),5),((6,10),6),((6,10),7),((6,10),8),((6,10),9),((6,10),10),((6,10),11),((6,10),12),((6,10),13),((6,10),14),((6,11),9),((6,11),13),((6,11),14),((6,11),15),((6,11),16),((6,11),17),((6,11),18)] := by
  unfold allowedTriples
  rw [N228Root173RefinedAlphabet.allowedTriples_eq]
  rfl

theorem allowedTriples_length : allowedTriples.length=65 := by
  rw [allowedTriples_eq]
  rfl

/-- Necessary fifth-cell alphabet for each actual root0,76,152. The
    full original First228 predicate is retained; no width or equal-root
    hypothesis is added, and membership asserts no existence. -/
theorem first228_prefix173_refined65_alphabet (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (c d x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,c,d,x]++T) :
    ((c,d),x) ∈ allowedTriples := by
  simp only [allowedTriples, List.mem_filter, retained, decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · exact N228Root173RefinedAlphabet.first228_prefix173_refined_alphabet
      Q h k c d x T hroot
  · rintro ⟨rfl,rfl,rfl⟩
    exact N228RootPrefix173FifthCuts.first228_no_prefix17311318
      Q h k T hroot
  · rintro ⟨rfl,rfl,rfl⟩
    exact N228RootPrefix173FifthCuts.first228_no_prefix1731155
      Q h k T hroot

theorem first228_prefix173_refined65_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::T) :
    ∃ c d x U, T=c::d::x::U ∧ ((c,d),x) ∈ allowedTriples := by
  obtain ⟨c,d,x,U,hT,_⟩ :=
    N228Root173RefinedAlphabet.first228_prefix173_refined_shape Q h k T hroot
  refine ⟨c,d,x,U,hT,?_⟩
  apply first228_prefix173_refined65_alphabet Q h k c d x U
  simpa only [hT] using hroot

#print axioms allowedTriples_eq
#print axioms allowedTriples_length
#print axioms first228_prefix173_refined65_alphabet
#print axioms first228_prefix173_refined65_shape
end N228Root173Refined65Alphabet
