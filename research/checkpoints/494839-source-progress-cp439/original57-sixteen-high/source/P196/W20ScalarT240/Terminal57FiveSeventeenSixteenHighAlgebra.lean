import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenLowAlgebra
import P196.W20ScalarT240.Terminal55SevenForwardJoinAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenHigh
open Terminal76Boundary Terminal57FiveSeventeenSixteenLow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourceCases (r alpha beta k gamma : Nat) : Prop :=
  (r=9 ∧ alpha=1 ∧ beta=1 ∧ k=9 ∧ gamma=1) ∨
  (r=10 ∧ alpha=0 ∧ k=9 ∧ gamma=1) ∨
  (r=10 ∧ alpha=1 ∧ k=10) ∨
  (r=11 ∧ alpha=0 ∧ k=11) ∨
  (r=12 ∧ alpha=1 ∧ k=14) ∨
  (r=13 ∧ alpha=0 ∧ k=15)

private def SourceGate (r : Fin 14) (alpha beta gamma : Fin 2) : Prop :=
  9≤r.val →
  (r.val+alpha.val)/10=1 →
  (sourceK r.val alpha.val beta.val+gamma.val)/10=1 →
  Terminal55SevenForwardJoin.Joint 7 18 (sourceS r.val alpha.val) →
  (r.val=13 → alpha.val=0) →
  SourceCases r.val alpha.val beta.val (sourceK r.val alpha.val beta.val) gamma.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (r : Fin 14) (alpha beta gamma : Fin 2) :
    Decidable (SourceGate r alpha beta gamma) := by
  unfold SourceGate SourceCases Terminal55SevenForwardJoin.Joint
  infer_instance

private theorem checked_source : ∀ r : Fin 14, ∀ alpha beta gamma : Fin 2,
    SourceGate r alpha beta gamma := by
  decide +kernel

theorem source_select (r : Fin 14) (alpha beta gamma : Fin 2)
    (lower : 9≤r.val) (source : (r.val+alpha.val)/10=1)
    (target : (sourceK r.val alpha.val beta.val+gamma.val)/10=1)
    (joint : Terminal55SevenForwardJoin.Joint 7 18 (sourceS r.val alpha.val))
    (boundary : r.val=13 → alpha.val=0) :
    SourceCases r.val alpha.val beta.val (sourceK r.val alpha.val beta.val) gamma.val :=
  checked_source r alpha beta gamma lower source target joint boundary

theorem source_values (r alpha beta k gamma : Nat)
    (selected : SourceCases r alpha beta k gamma) :
    k=9 ∨ k=10 ∨ k=11 ∨ k=14 ∨ k=15 := by
  unfold SourceCases at selected
  omega

def FutureCases (k : Nat) (a b c d : Fin 2) : Prop :=
  (k=11 ∧ a.val=0) ∨
  (k=11 ∧ a.val=1 ∧ c.val=0 ∧ d.val=0) ∨
  (k=14 ∧ a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0) ∨
  (k=15 ∧ a.val=1)

private def FutureGate (k : Nat) (a b c d : Fin 2) : Prop :=
  (k+a.val)/10=1 →
  ((row59 k a b).getD 5 0+c.val)/10=0 →
  ((row61 k a b c d).getD 4 0=10 ∨ (row61 k a b c d).getD 4 0=11) →
  FutureCases k a b c d

set_option synthInstance.maxSize 4096 in
private noncomputable instance (k : Nat) (a b c d : Fin 2) :
    Decidable (FutureGate k a b c d) := by
  unfold FutureGate FutureCases
  infer_instance

private theorem checked_nine : ∀ a b c d : Fin 2, FutureGate 9 a b c d := by
  decide +kernel
private theorem checked_ten : ∀ a b c d : Fin 2, FutureGate 10 a b c d := by
  decide +kernel
private theorem checked_eleven : ∀ a b c d : Fin 2, FutureGate 11 a b c d := by
  decide +kernel
private theorem checked_fourteen : ∀ a b c d : Fin 2, FutureGate 14 a b c d := by
  decide +kernel
private theorem checked_fifteen : ∀ a b c d : Fin 2, FutureGate 15 a b c d := by
  decide +kernel

theorem future_select (k : Nat) (a b c d : Fin 2)
    (values : k=9 ∨ k=10 ∨ k=11 ∨ k=14 ∨ k=15)
    (source : (k+a.val)/10=1)
    (middle : ((row59 k a b).getD 5 0+c.val)/10=0)
    (target : (row61 k a b c d).getD 4 0=10 ∨ (row61 k a b c d).getD 4 0=11) :
    FutureCases k a b c d := by
  rcases values with rfl | rfl | rfl | rfl | rfl
  · exact checked_nine a b c d source middle target
  · exact checked_ten a b c d source middle target
  · exact checked_eleven a b c d source middle target
  · exact checked_fourteen a b c d source middle target
  · exact checked_fifteen a b c d source middle target

theorem fourteen_ports (a b c d : Fin 2) (selected : FutureCases 14 a b c d) :
    a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 := by
  unfold FutureCases at selected
  omega

theorem fourteen_rows :
    row58 14 0=[16,18,11,15,14,9] ∧
    row59 14 0 0=[15,16,11,8,11,4] ∧
    row60 14 0 0 0=[11,14,3,18,2,9] := by
  decide +kernel

def next59 (r a : Nat) : Nat :=
  (r+1)%10+(9+(r+a)/10)%10
def next60 (s b : Nat) : Nat :=
  s%10+(s+b)%10

theorem next58_image (r a : Nat) :
    ((step 58 [16,18,11,15,14,9,r] a).take 7).getD 6 0=next59 r a := by
  rfl

theorem next59_image (s b : Nat) :
    ((step 59 [15,16,11,8,11,4,s] b).take 7).getD 6 0=next60 s b := by
  rfl

theorem zero_chain_excluded (r a s b t d : Nat)
    (source : (r+a)/10=0)
    (first : s=next59 r a)
    (middle : (s+b)/10=0)
    (second : t=next60 s b)
    (target : (t+d)/10=0) : False := by
  have lower : 9≤s := by
    unfold next59 at first
    rw [source] at first
    change s=(r+1)%10+9 at first
    omega
  have sNine : s=9 := by omega
  have bZero : b=0 := by omega
  have tEighteen : t=18 := by
    simpa only [next60,sNine,bZero] using second
  omega

def Selected (r alpha k : Nat) (a c d : Fin 2) : Prop :=
  (r=11 ∧ alpha=0 ∧ k=11 ∧
    (a.val=0 ∨ (a.val=1 ∧ c.val=0 ∧ d.val=0))) ∨
  (r=13 ∧ alpha=0 ∧ k=15 ∧ a.val=1)

theorem original_selected (r alpha beta k : Nat) (a b c d : Fin 2)
    (source : SourceCases r alpha beta k a.val)
    (future : FutureCases k a b c d)
    (notFourteen : k≠14) : Selected r alpha k a c d := by
  unfold SourceCases at source
  unfold FutureCases at future
  unfold Selected
  omega

theorem selected_values (r alpha k : Nat) (a c d : Fin 2)
    (selected : Selected r alpha k a c d) :
    (r=11 ∨ r=13) ∧ alpha=0 ∧ (k=11 ∨ k=15) ∧
      (k=15 → a.val=1) := by
  unfold Selected at selected
  omega

#print axioms source_select
#print axioms source_values
#print axioms future_select
#print axioms fourteen_ports
#print axioms fourteen_rows
#print axioms next58_image
#print axioms next59_image
#print axioms zero_chain_excluded
#print axioms original_selected
#print axioms selected_values
end W20ScalarT240.Terminal57FiveSeventeenSixteenHigh
