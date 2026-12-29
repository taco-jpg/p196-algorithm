import P196.W20ScalarT240.Terminal57EightFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenCut58
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (k : Fin 19) (e : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,14,k.val] e.val).take 6
def row59 (k : Fin 19) (e f : Fin 2) : List Nat :=
  (step 58 (row58 k e) f.val).take 6

/-- Three adjacent actual cut5 equations share the displayed sixth
entries. The first equation cannot be omitted. -/
private theorem three_high_checked : ∀ k : Fin 19, ∀ e f g : Fin 2,
    (k.val+e.val)/10=1 →
    ((row58 k e).getD 5 0+f.val)/10=1 →
    ((row59 k e f).getD 5 0+g.val)/10=1 →
    k.val=18 ∧ e.val=1 := by
  decide +kernel

theorem three_high (k : Fin 19) (e f g : Fin 2)
    (first : (k.val+e.val)/10=1)
    (second : ((row58 k e).getD 5 0+f.val)/10=1)
    (third : ((row59 k e f).getD 5 0+g.val)/10=1) :
    k.val=18 ∧ e.val=1 :=
  three_high_checked k e f g first second third

theorem source_sixteen (u D y a : Nat)
    (p : Terminal57EightFifth.SixthPort u D y a) (hu : u=16) :
    y=14 ∧ a=1 := by
  simp only [Terminal57EightFifth.SixthPort,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals omega

theorem future_fourteen : ∀ d : Fin 2,
    Terminal57EightFifth.row61 14 1 0 1 d=[7,6,8,14] := by
  decide +kernel

#print axioms three_high
#print axioms source_sixteen
#print axioms future_fourteen
end W20ScalarT240.Terminal56SixSixteenSixteenCut58
