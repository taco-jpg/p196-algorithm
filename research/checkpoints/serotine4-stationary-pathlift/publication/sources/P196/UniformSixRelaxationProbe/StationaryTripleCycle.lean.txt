prelude
import Init.Data.List.Basic
import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic

/-! A fixed-coordinate, three-retained-column recurrent certificate.
The arithmetic is the stationary-crop specialization of the existing
ThreeTailStep relation. The fourth coefficient and its preceding inlet
remain edge-local; no update equation for that fourth coefficient is
assumed. All three retained columns are shared through the six-phase wrap.
The previous accepted odd three-row, odd five-row, and even-nine interval
filters are required on all three retained columns at every phase.
This certifies a finite relaxation, not a physical cap or First228 stream. -/
namespace UniformSixRelaxationProbe.StationaryTripleCycle

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def uniform (t : Nat) : Nat := [2,4,8,16,14,10].getD (t%6) 0
abbrev Phase := Fin 6
def next (p : Phase) : Phase := ⟨(p.val+1)%6,Nat.mod_lt _ (by decide)⟩

structure Row where
  w : Nat
  z : Nat
  x : Nat
  v : Nat
  inlet : Nat
deriving DecidableEq

def lowWCarry (s : Row) : Nat := (s.v+s.inlet)/10
def lowZCarry (s : Row) : Nat := (s.w+lowWCarry s)/10
def lowXCarry (s : Row) : Nat := (s.z+lowZCarry s)/10
def highXCarry (p : Phase) (s : Row) : Nat := (s.x+uniform p.val/10)/10
def highZCarry (p : Phase) (s : Row) : Nat := (s.z+highXCarry p s)/10
def highWCarry (p : Phase) (s : Row) : Nat := (s.w+highZCarry p s)/10

def Valid (p : Phase) (s : Row) : Prop :=
  s.w≤18 ∧ s.z≤18 ∧ s.x≤18 ∧ s.v≤18 ∧ s.inlet≤1 ∧
  (uniform p.val+(s.x+lowXCarry s)/10)%10+
    (if p.val%2=0 then (s.x+uniform p.val/10)%10
     else (uniform p.val+uniform p.val/10)%10)=uniform (p.val+1)
instance (p : Phase) (s : Row) : Decidable (Valid p s) := by
  unfold Valid
  infer_instance

def nextW (p : Phase) (s : Row) : Nat :=
  (s.w+lowWCarry s)%10+
    (if p.val%2=0 then (s.v+highWCarry p s)%10 else (s.w+highZCarry p s)%10)
def nextZ (p : Phase) (s : Row) : Nat :=
  (s.z+lowZCarry s)%10+
    (if p.val%2=0 then (s.w+highZCarry p s)%10 else (s.z+highXCarry p s)%10)
def nextX (p : Phase) (s : Row) : Nat :=
  (s.x+lowXCarry s)%10+
    (if p.val%2=0 then (s.z+highXCarry p s)%10 else (s.x+uniform p.val/10)%10)

def Step (p : Phase) (s t : Row) : Prop :=
  Valid p s ∧ Valid (next p) t ∧ t.w=nextW p s ∧ t.z=nextZ p s ∧ t.x=nextX p s
instance (p : Phase) (s t : Row) : Decidable (Step p s t) := by
  unfold Step
  infer_instance

def Turns (a b c : Nat) : Prop :=
  (10≤a → a≤14 → b=2*(a-10) → 2*(a-10)+1≤c) ∧
  (4≤a → a≤8 → b=2*a+2 → c≤2*a+1)
instance (a b c : Nat) : Decidable (Turns a b c) := by
  unfold Turns
  infer_instance

def FourStepTurns (a b c d e : Nat) : Prop :=
  a≤1 → b=2*a+2 → c=2*a+2 → d=4*a+4 → 4*a+5≤e
instance (a b c d e : Nat) : Decidable (FourStepTurns a b c d e) := by
  unfold FourStepTurns
  infer_instance

def EvenNineInterval (a b c d r0 r1 : Nat) : Prop :=
  a=9 → 5≤b → b≤8 → c=2*b+1 → r0≤8 → 10≤r1 → 4*b-17≤d
instance (a b c d r0 r1 : Nat) : Decidable (EvenNineInterval a b c d r0 r1) := by
  unfold EvenNineInterval
  infer_instance

def ColumnFilters (p : Phase) (a b c d e r0 r1 : Nat) : Prop :=
  (p.val%2=1 → Turns a b c ∧ FourStepTurns a b c d e) ∧
  (p.val%2=0 → EvenNineInterval a b c d r0 r1)
instance (p : Phase) (a b c d e r0 r1 : Nat) :
    Decidable (ColumnFilters p a b c d e r0 r1) := by
  unfold ColumnFilters
  infer_instance

def Filters (p : Phase) (a b c d e : Row) : Prop :=
  ColumnFilters p a.w b.w c.w d.w e.w a.z b.z ∧
  ColumnFilters p a.z b.z c.z d.z e.z a.x b.x ∧
  ColumnFilters p a.x b.x c.x d.x e.x (uniform p.val) (uniform (p.val+1))
instance (p : Phase) (a b c d e : Row) : Decidable (Filters p a b c d e) := by
  unfold Filters
  infer_instance

def Certificate (p : Phase) (a b c d e : Row) : Prop :=
  Step p a b ∧ Filters p a b c d e
instance (p : Phase) (a b c d e : Row) : Decidable (Certificate p a b c d e) := by
  unfold Certificate
  infer_instance

def cycle (p : Phase) : Row :=
  [⟨0,2,2,1,0⟩,⟨1,2,4,0,0⟩,⟨2,4,8,9,1⟩,
   ⟨12,6,12,10,0⟩,⟨5,14,5,4,0⟩,⟨9,10,10,10,0⟩].getD
    p.val ⟨0,0,0,0,0⟩

/-- One literal six-row witness, including every wrap and every filter. -/
theorem cycle_certificate (p : Phase) :
    Certificate p (cycle p) (cycle (next p)) (cycle (next (next p)))
      (cycle (next (next (next p)))) (cycle (next (next (next (next p))))) := by
  have checks : ∀ q : Phase,
      Certificate q (cycle q) (cycle (next q)) (cycle (next (next q)))
        (cycle (next (next (next q)))) (cycle (next (next (next (next q))))) := by
    decide +kernel
  exact checks p

theorem cycle_nonreference : (cycle ⟨3,by decide⟩).x≠uniform 3 := by
  decide +kernel

/-- A recurrent component survives temporal coherence of three columns
and all the stated accepted temporal filters. -/
theorem filtered_three_column_cycle : ∃ W : Phase -> Row,
    (∀ p, Certificate p (W p) (W (next p)) (W (next (next p)))
      (W (next (next (next p)))) (W (next (next (next (next p)))))) ∧
    ∃ p, (W p).x≠uniform p.val :=
  ⟨cycle,cycle_certificate,⟨⟨3,by decide⟩,cycle_nonreference⟩⟩

def phase (t : Nat) : Phase := ⟨t%6,Nat.mod_lt _ (by decide)⟩
def walk (t : Nat) : Row := cycle (phase t)

private theorem phase_succ (t : Nat) : phase (t+1)=next (phase t) := by
  apply Fin.eq_of_val_eq
  change (t+1)%6=(t%6+1)%6
  simp only [Nat.add_mod,Nat.mod_mod]

theorem infinite_certificates (t : Nat) :
    Certificate (phase t) (walk t) (walk (t+1)) (walk (t+1+1))
      (walk (t+1+1+1)) (walk (t+1+1+1+1)) := by
  simpa only [walk,phase_succ] using cycle_certificate (phase t)

theorem recurrent_nonreference (k : Nat) :
    (walk (6*k+3)).x≠uniform (6*k+3) := by
  have hm : (6*k+3)%6=3 := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.zero_mod,Nat.zero_add,Nat.mod_mod]
  have hp : phase (6*k+3)=⟨3,by decide⟩ := by
    apply Fin.eq_of_val_eq
    exact hm
  have hu : uniform (6*k+3)=uniform 3 := by
    simp only [uniform,hm]
  simpa only [walk,hp,hu] using cycle_nonreference

#print axioms cycle_certificate
#print axioms cycle_nonreference
#print axioms filtered_three_column_cycle
#print axioms infinite_certificates
#print axioms recurrent_nonreference
end UniformSixRelaxationProbe.StationaryTripleCycle
