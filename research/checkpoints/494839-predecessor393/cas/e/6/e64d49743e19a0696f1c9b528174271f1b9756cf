import P196.W20ScalarT240.Terminal61TwoAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthAlgebra

namespace W20ScalarT240.Terminal57NineThird
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,x.val] a.val).take 3
def row59 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 x a) b.val).take 3
def row60 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 x a b) c.val).take 3
def row61 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 x a b c) d.val).take 2

def Selection (a c d y : Nat) : Prop :=
  (a=0 ∧ c=0 ∧ d=0 ∧ y=4) ∨
  (a=0 ∧ c=1 ∧ y=6) ∨ (a=1 ∧ c=1 ∧ y=8)
private instance (a c d y : Nat) : Decidable (Selection a c d y) := by
  unfold Selection
  infer_instance

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row58 x a).getD 0 0=16 →
  (row59 x a b).getD 0 0=15 →
  (row60 x a b c).getD 0 0=11 →
  (row61 x a b c d).getD 0 0=7 →
  (row61 x a b c d).getD 1 0∈[1,4,6,8] →
  x.val=7 ∧ Selection a.val c.val d.val ((row61 x a b c d).getD 1 0) ∧
  (row61 x a b c d).getD 1 0∈[4,6,8]
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem seven : ∀ a b c d : Fin 2, Gate 7 a b c d := by decide +kernel
private theorem eight : ∀ a b c d : Fin 2, Gate 8 a b c d := by decide +kernel
private theorem nine : ∀ a b c d : Fin 2, Gate 9 a b c d := by decide +kernel
private theorem ten : ∀ a b c d : Fin 2, Gate 10 a b c d := by decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (hx : x.val∈[7,8,9,10]) : Gate x a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h | h | h | h
  · have e : x=(7 : Fin 19) := Fin.ext h
    simpa only [e] using seven a b c d
  · have e : x=(8 : Fin 19) := Fin.ext h
    simpa only [e] using eight a b c d
  · have e : x=(9 : Fin 19) := Fin.ext h
    simpa only [e] using nine a b c d
  · have e : x=(10 : Fin 19) := Fin.ext h
    simpa only [e] using ten a b c d

private theorem previous_rows_checked : ∀ b c d : Fin 2,
    Terminal53TwoFourth.row54 9 1=[5,1,6,9] ∧
    Terminal53TwoFourth.row55 9 1 b=[7,6,7,15+b.val] ∧
    Terminal53TwoFourth.row56 9 1 b c=[14,12,15,10+2*b.val+c.val] ∧
    Terminal53TwoFourth.row57 9 1 b c d=[8,9,7+2*b.val+c.val] := by
  decide +kernel

theorem previous_rows (b c d : Fin 2) :
    Terminal53TwoFourth.row54 9 1=[5,1,6,9] ∧
    Terminal53TwoFourth.row55 9 1 b=[7,6,7,15+b.val] ∧
    Terminal53TwoFourth.row56 9 1 b c=[14,12,15,10+2*b.val+c.val] ∧
    Terminal53TwoFourth.row57 9 1 b c d=[8,9,7+2*b.val+c.val] :=
  previous_rows_checked b c d

/-- A counterexample to the discarded empty-head-relaxation claim only.
These prefixes are not asserted to extend to complete physical caps. -/
theorem relaxed61_witness :
    Terminal61Two.row62 1 1=[15,3] ∧
    Terminal61Two.row63 1 1 0=[7,9] ∧
    Terminal61Two.row64 1 1 0 1=[15,9] ∧
    Terminal61Two.row65 1 1 0 1 0=[5] := by decide +kernel

#print axioms certificate
#print axioms previous_rows
#print axioms relaxed61_witness
end W20ScalarT240.Terminal57NineThird
