import P196.W20ScalarT240.Terminal61EightFourthAlgebra
import P196.W20ScalarT240.Terminal57FiveNineReturnAlgebra

namespace W20ScalarT240.Terminal57FiveFifteenTenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def small62 (i : Fin 4) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,16,7+i.val] a.val).take 5
def small63 (i : Fin 4) (a b : Fin 2) : List Nat :=
  (step 62 (small62 i a) b.val).take 5
def small64 (i : Fin 4) (a b c : Fin 2) : List Nat :=
  (step 63 (small63 i a b) c.val).take 5
def small65 (i : Fin 4) (a b c d : Fin 2) : List Nat :=
  (step 64 (small64 i a b c) d.val).take 4

def SmallExit (q : List Nat) : Prop :=
  (q.take 3=[5,17,16] ∧ q.getD 3 0∈[16,17,18]) ∨
  (q.take 3=[5,17,17] ∧ q.getD 3 0∈[0,9])

private noncomputable instance (q : List Nat) : Decidable (SmallExit q) := by
  unfold SmallExit
  infer_instance

private def SmallGate (i : Fin 4) (a b c d : Fin 2) : Prop :=
  (7+i.val+a.val)/10=0 →
  ((small63 i a b).getD 4 0+c.val)/10=0 →
  SmallExit (small65 i a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 4) (a b c d : Fin 2) :
    Decidable (SmallGate i a b c d) := by
  unfold SmallGate
  infer_instance

private theorem small_checked : ∀ i : Fin 4, ∀ a b c d : Fin 2,
    SmallGate i a b c d := by
  decide +kernel

theorem small_certificate (i : Fin 4) (a b c d : Fin 2)
    (first : (7+i.val+a.val)/10=0)
    (third : ((small63 i a b).getD 4 0+c.val)/10=0) :
    SmallExit (small65 i a b c d) :=
  small_checked i a b c d first third

theorem sixteen_ports (w a c d r : Nat)
    (selected : Terminal61EightFourth.Selection 12 w a c d r)
    (hw : w=16) : a=0 ∧ c=0 := by
  simp only [Terminal61EightFourth.Selection,Terminal61EightFourth.Eleven,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at selected
  omega

theorem ten_ports (w x a b c r : Nat)
    (selected : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hx : x=10) : a=0 ∧ r=15+c := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at selected
  omega

def future58 (y : Fin 10) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,15,10,y.val] a.val).take 6
def future59 (y : Fin 10) (a b : Fin 2) : List Nat :=
  (step 58 (future58 y a) b.val).take 6
def future60 (y : Fin 10) (a b c : Fin 2) : List Nat :=
  (step 59 (future59 y a b) c.val).take 6
def future61 (y : Fin 10) (a b c d : Fin 2) : List Nat :=
  (step 60 (future60 y a b c) d.val).take 5

private def FutureGate (y : Fin 10) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=0 →
  ((future59 y a b).getD 5 0+c.val)/10=1 →
  (future61 y a b c d).take 4=[7,8,12,16] ∧
    ((7≤(future61 y a b c d).getD 4 0 ∧
        (future61 y a b c d).getD 4 0≤10) ∨
      (future61 y a b c d).getD 4 0=16 ∨
      (future61 y a b c d).getD 4 0=17)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 10) (a b c d : Fin 2) :
    Decidable (FutureGate y a b c d) := by
  unfold FutureGate
  infer_instance

private theorem future_checked : ∀ y : Fin 10, ∀ a b c d : Fin 2,
    FutureGate y a b c d := by
  decide +kernel

theorem future_certificate (y : Fin 10) (a b c d : Fin 2)
    (first : (y.val+a.val)/10=0)
    (middle : ((future59 y a b).getD 5 0+c.val)/10=1) :
    (future61 y a b c d).take 4=[7,8,12,16] ∧
      ((7≤(future61 y a b c d).getD 4 0 ∧
          (future61 y a b c d).getD 4 0≤10) ∨
        (future61 y a b c d).getD 4 0=16 ∨
        (future61 y a b c d).getD 4 0=17) :=
  future_checked y a b c d first middle

/-- The high output is a real relaxed scalar arm, not an actual caps witness.
The original caller removes it only through the SAME actual61 cut4-zero gate. -/
theorem future_high_witness :
    ((3 : Fin 10).val+(1 : Fin 2).val)/10=0 ∧
    ((future59 3 1 0).getD 5 0+(1 : Fin 2).val)/10=1 ∧
    future61 3 1 0 1 0=[7,8,12,16,16] := by
  decide +kernel

theorem without_ten_pairs (w x a b c r : Nat)
    (selected : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hne : x≠10) :
    (x,a)∈[(9,1),(14,0),(14,1)] := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

#print axioms small_certificate
#print axioms sixteen_ports
#print axioms ten_ports
#print axioms future_certificate
#print axioms future_high_witness
#print axioms without_ten_pairs
end W20ScalarT240.Terminal57FiveFifteenTenClosed
