import P196.W20ScalarT240.Terminal17ElevenNineClosedAlgebra
import P196.W20ScalarT240.Terminal17ElevenSeventhAlgebra

namespace W20ScalarT240.Terminal17ElevenEightSelected
open ExceptionalPrefix Terminal76Boundary Terminal17ElevenEarlySixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def EightTailGate (n : Fin 19) (c d : Fin 2) : Prop :=
  5≤n.val → (n.val+c.val)/10=0 →
  ((step 16 ((step 15 [8,11,6,11,13,11,n.val] c.val).take 7) d.val).take 6).getD 5 0=8 →
  n.val=6 ∧ c.val=1 ∧
  (step 15 [8,11,6,11,13,11,n.val] c.val).take 7=[17,2,14,3,8,3,14]

private noncomputable instance (n : Fin 19) (c d : Fin 2) :
    Decidable (EightTailGate n c d) := by
  unfold EightTailGate
  infer_instance

private theorem eight_tail : ∀ n : Fin 19, ∀ c d : Fin 2, EightTailGate n c d := by
  decide +kernel

theorem eight_source_profile (i : Fin 2) (y : Fin 19) (e b c d : Fin 2)
    (gate13 : (y.val+e.val)/10=1-i.val)
    (gate15 : ((row15 i y e b).getD 6 0+c.val)/10=0)
    (h8 : (row17 i y e b c d).getD 5 0=8) :
    c.val=1 ∧ row15 i y e b=[8,11,6,11,13,11,6] ∧
      row16 i y e b c=[17,2,14,3,8,3,14] := by
  have lower := Terminal17ElevenNineClosed.row15_lower i y e b gate13
  let n : Fin 19 := ⟨(row15 i y e b).getD 6 0,Nat.lt_succ_of_le lower.2.1⟩
  have q15 : row15 i y e b=[8,11,6,11,13,11,n.val] := lower.2.2
  have h8tail :
      ((step 16 ((step 15 [8,11,6,11,13,11,n.val] c.val).take 7) d.val).take 6).getD 5 0=8 := by
    simpa only [row17,row16,q15] using h8
  have p := eight_tail n c d lower.1 gate15 h8tail
  refine ⟨p.2.1,?_,?_⟩
  · have q := q15
    rw [p.1] at q
    exact q
  · change (step 15 (row15 i y e b) c.val).take 7=[17,2,14,3,8,3,14]
    rw [q15]
    exact p.2.2

theorem step16_seventh_fourteen (z a : Nat) (hz : z≤18) (ha : a≤1) :
    (step 16 [17,2,14,3,8,3,14,z] a).getD 6 0=
      (z+1)%10+4+(z+a)/10 ∧
    4≤(z+1)%10+4+(z+a)/10 ∧ (z+1)%10+4+(z+a)/10≤14 := by
  have q : (z+a)/10≤1 := by omega
  refine ⟨?_,by omega,by omega⟩
  change (z+1)%10+(14+(z+a)/10)%10=(z+1)%10+4+(z+a)/10
  omega

def EightSevenths (z a u : Nat) : Prop :=
  (z=10 ∧ a=1 ∧ u=10) ∨ (z=11 ∧ a=0 ∧ u=11) ∨
  (z=12 ∧ a=1 ∧ u=14) ∨ (z=13 ∧ a=0 ∧ u=15)

theorem eight_sevenths_selection (k z a u : Nat)
    (p : Terminal17ElevenSeventh.SourceCases k z a u) (hk : k=0) (hz : z≤14) :
    EightSevenths z a u := by
  unfold Terminal17ElevenSeventh.SourceCases at p
  unfold EightSevenths
  omega

def image18 (z : Nat) : Nat := if z=10 then 1 else if z=11 then 2 else if z=12 then 5 else 6

theorem selected_row18 (z : Fin 19) (a : Fin 2) (u : Nat)
    (p : EightSevenths z.val a.val u) :
    Terminal17ElevenSeventh.row18 0 z a=[1,15,17,3,3,18,image18 z.val] ∧
      image18 z.val≤6 := by
  rcases p with p | p | p | p
  · have zz : z=(10 : Fin 19) := Fin.ext p.1
    have aa : a=(1 : Fin 2) := Fin.ext p.2.1
    rw [zz,aa]
    decide +kernel
  · have zz : z=(11 : Fin 19) := Fin.ext p.1
    have aa : a=(0 : Fin 2) := Fin.ext p.2.1
    rw [zz,aa]
    decide +kernel
  · have zz : z=(12 : Fin 19) := Fin.ext p.1
    have aa : a=(1 : Fin 2) := Fin.ext p.2.1
    rw [zz,aa]
    decide +kernel
  · have zz : z=(13 : Fin 19) := Fin.ext p.1
    have aa : a=(0 : Fin 2) := Fin.ext p.2.1
    rw [zz,aa]
    decide +kernel

#print axioms eight_source_profile
#print axioms step16_seventh_fourteen
#print axioms eight_sevenths_selection
#print axioms selected_row18
end W20ScalarT240.Terminal17ElevenEightSelected
