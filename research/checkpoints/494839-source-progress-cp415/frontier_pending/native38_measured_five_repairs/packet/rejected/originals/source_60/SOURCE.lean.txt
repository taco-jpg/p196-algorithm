import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneNinthAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightOneSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selected (y a c d x k : Nat) : Prop :=
  (y=0 ∧ a=1 ∧ c=1 ∧ x=9 ∧ k=1) ∨
  (y=5 ∧ ((a=0 ∧ c=1 ∧ x=9 ∧ k=1) ∨
          (a=1 ∧ c=0 ∧ x=10+d))) ∨
  (y=7 ∧ a=1 ∧ x=9+c ∧ (c=0 → k=1))

private theorem high_zero : ∀ a b c d k : Fin 2,
    ((Terminal61FourteenEightOneSeventh.row65 0 a b c d).getD 5 0+k.val)/10=1 →
    Selected 0 a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 0 a b c d).getD 5 0) k.val := by
  unfold Selected
  decide +kernel

private theorem high_five : ∀ a b c d k : Fin 2,
    ((Terminal61FourteenEightOneSeventh.row65 5 a b c d).getD 5 0+k.val)/10=1 →
    Selected 5 a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 5 a b c d).getD 5 0) k.val := by
  unfold Selected
  decide +kernel

private theorem high_six : ∀ a b c d k : Fin 2,
    ((Terminal61FourteenEightOneSeventh.row65 6 a b c d).getD 5 0+k.val)/10=1 →
    Selected 6 a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 6 a b c d).getD 5 0) k.val := by
  unfold Selected
  decide +kernel

private theorem high_seven : ∀ a b c d k : Fin 2,
    ((Terminal61FourteenEightOneSeventh.row65 7 a b c d).getD 5 0+k.val)/10=1 →
    Selected 7 a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 7 a b c d).getD 5 0) k.val := by
  unfold Selected
  decide +kernel

theorem high_ports (y : Fin 19) (a b c d k : Fin 2)
    (domain : y.val∈[0,5,6,7])
    (high : ((Terminal61FourteenEightOneSeventh.row65 y a b c d).getD 5 0+k.val)/10=1) :
    Selected y.val a.val c.val d.val
      ((Terminal61FourteenEightOneSeventh.row65 y a b c d).getD 5 0) k.val := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at domain
  rcases domain with hy | hy | hy | hy
  · have eq : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact high_zero a b c d k high
  · have eq : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact high_five a b c d k high
  · have eq : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact high_six a b c d k high
  · have eq : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact high_seven a b c d k high

theorem nine_late_positive : ∀ d e f g h : Fin 2,
    4≤(Terminal56SixSixteenSixteenTwoOneNinth.row61 9 1 d e f g h).getD 6 0 := by
  decide +kernel

theorem ten_late_zero : ∀ d e f g h : Fin 2,
    ((Terminal56SixSixteenSixteenTwoOneNinth.row59 10 0 d e f).getD 7 0+g.val)/10=0 →
    (Terminal56SixSixteenSixteenTwoOneNinth.row61 10 0 d e f g h).getD 6 0=0 →
    e.val=1 ∧ g.val=0 ∧ h.val=1 ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row56 10 0=[14,12,6,10,16,16,5,1,1] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row57 10 0 d=[8,9,7,8,14,12,6,2] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row58 10 0 d e=[16,18,14,17,9,5,13,5] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row59 10 0 d e f=[15,16,14,13,7,15,9,9] ∧
    Terminal56SixSixteenSixteenTwoOneNinth.row60 10 0 d e f g=[11,14,10,7,16,10,9,9] := by
  decide +kernel

def next58 (r a : Nat) : Nat := r%10+(r+a)%10
def next59 (u b : Nat) : Nat := u%10+(5+(u+b)/10)%10
def next60 (v c : Nat) : Nat := (v+1)%10+(v+c)%10
def next61 (w d : Nat) : Nat := (w+1)%10+(9+(w+d)/10)%10

theorem coordinate58 (r a : Nat) :
    ((step 57 [8,9,7,8,14,12,6,2,r] a).take 9).getD 8 0=next58 r a := by rfl

theorem coordinate59 (u b : Nat) :
    ((step 58 [16,18,14,17,9,5,13,5,u] b).take 9).getD 8 0=next59 u b := by rfl

theorem coordinate60 (v c : Nat) :
    ((step 59 [15,16,14,13,7,15,9,9,v] c).take 9).getD 8 0=next60 v c := by rfl

theorem coordinate61 (w d : Nat) :
    ((step 60 [11,14,10,7,16,10,9,9,w] d).take 8).getD 7 0=next61 w d := by rfl

theorem late_one : ∀ r : Fin 19, ∀ a b c d : Fin 2,
    r.val≤11 →
    (r.val+a.val)/10=1 →
    (next59 (next58 r.val a.val) b.val+c.val)/10=0 →
    (next60 (next59 (next58 r.val a.val) b.val) c.val+d.val)/10=1 →
    9≤next61 (next60 (next59 (next58 r.val a.val) b.val) c.val) d.val →
    r.val=11 ∧ a.val=1 := by
  unfold next58 next59 next60 next61
  decide +kernel

theorem low56_nine : ∀ L : Fin 2,
    (norm [14,12,6,10,16,16,5,1,1] L.val).snd=0 := by
  decide +kernel

#print axioms high_ports
#print axioms nine_late_positive
#print axioms ten_late_zero
#print axioms late_one
#print axioms low56_nine
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneHighClosed
