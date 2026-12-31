import P196.W20ScalarT240.Terminal57FiveFifteenFourteenHighClosedAlgebra
import P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal57FiveFifteenFourteenNext
open Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def incoming57 (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 56 [14,12,15,9,5,u.val] b.val).take 5

theorem incoming_sixth_cases (u : Fin 19) (b : Fin 2)
    (target : (incoming57 u b).getD 4 0=14) :
    (u.val=9 ∧ b.val=0) ∨ u.val=18 := by
  have checked : ∀ u : Fin 19, ∀ b : Fin 2,
      (incoming57 u b).getD 4 0=14 →
      (u.val=9 ∧ b.val=0) ∨ u.val=18 := by
    decide +kernel
  exact checked u b target

theorem sixth_not_physical (u : Nat)
    (values : u=9 ∨ u=18) (physical : u∈[14,2,8]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at physical
  omega

def extended57 (u : Nat) (r : Fin 19) (d : Fin 2) : List Nat :=
  (step 56 [14,12,15,9,5,u,r.val] d.val).take 6

theorem nine_lower (r : Fin 19) (d : Fin 2)
    (link : (r.val+d.val)/10=0) :
    8≤(extended57 9 r d).getD 5 0 := by
  have checked : ∀ r : Fin 19, ∀ d : Fin 2,
      (r.val+d.val)/10=0 → 8≤(extended57 9 r d).getD 5 0 := by
    decide +kernel
  exact checked r d link

theorem eighteen_lower (r : Fin 19) (d : Fin 2) :
    8≤(extended57 18 r d).getD 5 0 := by
  have checked : ∀ r : Fin 19, ∀ d : Fin 2,
      8≤(extended57 18 r d).getD 5 0 := by
    decide +kernel
  exact checked r d

theorem low_ports (w x a b c r : Nat)
    (selection : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hx : x=14) (ha : a=0) : c=b := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at selection
  omega

def row58 (i : Fin 2) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,15,14,8+i.val] a.val).take 6
def row59 (i : Fin 2) (a b : Fin 2) : List Nat :=
  (step 58 (row58 i a) b.val).take 6
def row60 (i : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 i a b) c.val).take 6
def row61 (i : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 i a b c) d.val).take 5

def FutureResult (i : Fin 2) (a b c d : Fin 2) : Prop :=
  (i.val=0 ∧ a.val=1 ∧ c.val=1 ∧
    row60 i a b c=[11,14,3,9,5,9] ∧
    row61 i a b c d=[7,8,12,14,14+d.val]) ∨
  (i.val=1 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0 ∧
    row60 i a b c=[11,14,3,9,2,18] ∧
    row61 i a b c d=[7,8,12,11,11])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 2) (a b c d : Fin 2) :
    Decidable (FutureResult i a b c d) := by
  unfold FutureResult
  infer_instance

private theorem checked_future : ∀ i : Fin 2, ∀ a b c d : Fin 2,
    (8+i.val+a.val)/10=0 →
    ((row59 i a b).getD 5 0+c.val)/10=
      ((row58 i a).getD 5 0+b.val)/10 →
    FutureResult i a b c d := by
  decide +kernel

theorem future_certificate (i : Fin 2) (a b c d : Fin 2)
    (first : (8+i.val+a.val)/10=0)
    (same_old : ((row59 i a b).getD 5 0+c.val)/10=
      ((row58 i a).getD 5 0+b.val)/10) :
    FutureResult i a b c d :=
  checked_future i a b c d first same_old

def high62 (i : Fin 2) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,14,14+i.val] a.val).take 5
def high63 (i : Fin 2) (a b : Fin 2) : List Nat :=
  (step 62 (high62 i a) b.val).take 5
def high64 (i : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 63 (high63 i a b) c.val).take 5
def high65 (i : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 64 (high64 i a b c) d.val).take 4

private theorem checked_high : ∀ i : Fin 2, ∀ a b c d : Fin 2,
    (high65 i a b c d).take 3=[5,17,11] ∧
      ((high65 i a b c d).getD 3 0∈[12,13,16,17,18] →
        i.val=1 ∧ a.val=1 ∧ c.val=0 ∧ high65 i a b c d=[5,17,11,12]) := by
  decide +kernel

theorem high_certificate (i : Fin 2) (a b c d : Fin 2) :
    (high65 i a b c d).take 3=[5,17,11] ∧
      ((high65 i a b c d).getD 3 0∈[12,13,16,17,18] →
        i.val=1 ∧ a.val=1 ∧ c.val=0 ∧ high65 i a b c d=[5,17,11,12]) :=
  checked_high i a b c d

def low62 (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,11,11] a.val).take 5
def low63 (a b : Fin 2) : List Nat :=
  (step 62 (low62 a) b.val).take 5
def low64 (a b c : Fin 2) : List Nat :=
  (step 63 (low63 a b) c.val).take 5
def low65 (a b c d : Fin 2) : List Nat :=
  (step 64 (low64 a b c) d.val).take 4

private theorem checked_low : ∀ a b c d : Fin 2,
    (low65 a b c d).take 3=[5,17,17] ∧
      ((low65 a b c d).getD 3 0∈[2,3,7] →
        a.val=1 ∧ c.val=0 ∧ low65 a b c d=[5,17,17,7]) := by
  decide +kernel

theorem low_certificate (a b c d : Fin 2) :
    (low65 a b c d).take 3=[5,17,17] ∧
      ((low65 a b c d).getD 3 0∈[2,3,7] →
        a.val=1 ∧ c.val=0 ∧ low65 a b c d=[5,17,17,7]) :=
  checked_low a b c d


def blocked61 (s : Fin 19) (k : Fin 2) : List Nat :=
  (step 60 [11,14,3,9,5,9,s.val] k.val).take 6

theorem blocked_certificate (s : Fin 19) (k e : Fin 2)
    (source : (s.val+k.val)/10=1)
    (target : ((blocked61 s k).getD 5 0+e.val)/10=1) :
    s.val=9 ∧ k.val=1 ∧ e.val=1 := by
  have checked : ∀ s : Fin 19, ∀ k e : Fin 2,
      (s.val+k.val)/10=1 →
      ((blocked61 s k).getD 5 0+e.val)/10=1 →
      s.val=9 ∧ k.val=1 ∧ e.val=1 := by
    decide +kernel
  exact checked s k e source target

theorem blocked_low (l : Nat) (hl : l≤1) :
    (norm [11,14,3,9,5,9,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> decide

#print axioms incoming_sixth_cases
#print axioms sixth_not_physical
#print axioms nine_lower
#print axioms eighteen_lower
#print axioms low_ports
#print axioms future_certificate
#print axioms high_certificate
#print axioms low_certificate
#print axioms blocked_certificate
#print axioms blocked_low
end W20ScalarT240.Terminal57FiveFifteenFourteenNext
