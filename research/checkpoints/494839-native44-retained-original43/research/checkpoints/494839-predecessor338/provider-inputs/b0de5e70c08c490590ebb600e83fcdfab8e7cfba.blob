import P196.W20ScalarT240.Terminal65ThirdAlgebra

namespace W20ScalarT240.Terminal61EightFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (z w : Nat) (a : Fin 2) : List Nat :=
  (step 61 [7,8,z,w] a.val).take 4
def row63 (z w : Nat) (a b : Fin 2) : List Nat :=
  (step 62 (row62 z w a) b.val).take 4
def row64 (z w : Nat) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 z w a b) c.val).take 4
def row65 (z w : Nat) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 z w a b c) d.val).take 3

/-- This is projected from the accepted same-row61/65 selection. -/
def SourceEntry (z q v : Nat) : Prop :=
  (z=11 ∧ q=1 ∧ v=13) ∨
  (z=12 ∧ q=0 ∧ v=15) ∨
  (z=12 ∧ q=1 ∧ v=17)

/-- The unused phase62 inlet and the phase64 inlet stay independent. -/
def Eleven (w a c r : Nat) : Prop :=
  (((w=10 ∧ a=0) ∨ (w=14 ∧ a=1)) ∧ c=1 ∧ r=4) ∨
  (((w=10 ∧ a=1) ∨ (w=15 ∧ a=0)) ∧ c=1 ∧ r=6) ∨
  (((w=11 ∧ a=0) ∨ (w=15 ∧ a=1)) ∧
    ((c=0 ∧ r=7) ∨ (c=1 ∧ r=8))) ∨
  (((w=11 ∧ a=1) ∨ (w=16 ∧ a=0)) ∧ c=0 ∧ r=9)

def TwelveLow (w a c d r : Nat) : Prop :=
  (((w=0 ∧ a=1) ∨ (w=5 ∧ a=0)) ∧ c=0 ∧ r=9) ∨
  (((w=1 ∧ a=1) ∨ (w=6 ∧ a=0)) ∧ c=1 ∧ r=14) ∨
  (((w=2 ∧ a=0) ∨ (w=6 ∧ a=1)) ∧ c=0 ∧ d=0 ∧ r=14)

def TwelveHigh (w a c d r : Nat) : Prop :=
  (((w=10 ∧ a=0) ∨ (w=14 ∧ a=1)) ∧ r=11+c) ∨
  (((w=11 ∧ a=0) ∨ (w=15 ∧ a=1)) ∧ c=1 ∧ r=16) ∨
  (((w=11 ∧ a=1) ∨ (w=16 ∧ a=0)) ∧ c=0 ∧ r=16+d)

def Selection (z w a c d r : Nat) : Prop :=
  (z=11 ∧ Eleven w a c r) ∨
  (z=12 ∧ (TwelveLow w a c d r ∨ TwelveHigh w a c d r))

private def Gate (z w : Nat) (a b c d : Fin 2) : Prop :=
  SourceEntry z ((w+a.val)/10) ((row65 z w a b c d).getD 1 0) →
  Terminal65Third.ThirdValues ((row65 z w a b c d).getD 1 0)
    ((row65 z w a b c d).getD 2 0) →
  Selection z w a.val c.val d.val ((row65 z w a b c d).getD 2 0) ∧
  ((row63 z w a b).getD 3 0+c.val)/10=0 ∧
  (z=11 → ((row64 z w a b c).getD 3 0+d.val)/10=1)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z w : Nat) (a b c d : Fin 2) :
    Decidable (Gate z w a b c d) := by
  unfold Gate SourceEntry Terminal65Third.ThirdValues
    Selection Eleven TwelveLow TwelveHigh
  infer_instance

private theorem eleven_gate : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate 11 w.val a b c d := by
  decide +kernel

/-- The already excluded source61[7,8,12,18] is outside this new domain. -/
private theorem twelve_gate : ∀ w : Fin 18, ∀ a b c d : Fin 2,
    Gate 12 w.val a b c d := by
  decide +kernel

theorem certificate (z : Nat) (w : Fin 19) (a b c d : Fin 2)
    (hz : z=11 ∨ z=12)
    (allowed : z=11 ∨ w.val≠18)
    (entry : SourceEntry z ((w.val+a.val)/10) ((row65 z w.val a b c d).getD 1 0))
    (later : Terminal65Third.ThirdValues ((row65 z w.val a b c d).getD 1 0)
      ((row65 z w.val a b c d).getD 2 0)) :
    Selection z w.val a.val c.val d.val ((row65 z w.val a b c d).getD 2 0) ∧
    ((row63 z w.val a b).getD 3 0+c.val)/10=0 ∧
    (z=11 → ((row64 z w.val a b c).getD 3 0+d.val)/10=1) := by
  rcases hz with rfl | rfl
  · exact eleven_gate w a b c d entry later
  · have wb := w.isLt
    have wn : w.val≠18 := by omega
    exact twelve_gate ⟨w.val,by omega⟩ a b c d entry later

theorem entry_eleven (q v : Nat) (h : SourceEntry 11 q v) : q=1 ∧ v=13 := by
  unfold SourceEntry at h
  omega

theorem entry_twelve (q v : Nat) (h : SourceEntry 12 q v) :
    (q=0 ∧ v=15) ∨ (q=1 ∧ v=17) := by
  unfold SourceEntry at h
  omega

/-- The target-nine exclusion is an accepted actual supplier, not a new gate. -/
theorem selected_eleven (w a c d r : Nat)
    (h : Selection 11 w a c d r) (hn : r≠9) :
    w∈[10,11,14,15] ∧ r∈[4,6,7,8] := by
  simp only [Selection,Eleven,TwelveLow,TwelveHigh,
    List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

theorem selected_twelve (w a c d r : Nat) (hc : c≤1) (hd : d≤1)
    (h : Selection 12 w a c d r) :
    ((w+a)/10=0 ∧ w∈[0,1,2,5,6] ∧ r∈[9,14]) ∨
    ((w+a)/10=1 ∧ w∈[10,11,14,15,16] ∧ r∈[11,12,16,17]) := by
  simp only [Selection,Eleven,TwelveLow,TwelveHigh,
    List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

#print axioms certificate
#print axioms entry_eleven
#print axioms entry_twelve
#print axioms selected_eleven
#print axioms selected_twelve
end W20ScalarT240.Terminal61EightFourth
