prelude
import Init.Data.List.Basic
import Init.Data.Fin.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic

/-! A recurrent witness after both three-row and five-row turn filters.
The base definitions are copied verbatim from preserved uncompiled Cycle
source9bb852bb; no old theorem is imported or assumed. Both coordinates
satisfy the interval filters from accepted OddExtremalTurn sourcec5efb986
and the five-row implication proposed in FourStepTurn source17927aca.
This is an abstract coefficient graph. Its witness supplies no Fields.Laws,
shared earlier-word realization, physical cap, decimal orbit, or P196 verdict.
The earlier uncompiled7ab8 certificate remains preserved as revision01. -/
namespace UniformSixRelaxationProbe.FilteredCycle

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def uniform (t : Nat) : Nat := [2,4,8,16,14,10].getD (t%6) 0
abbrev Phase := Fin 6
def next (p : Phase) : Phase := ⟨(p.val+1)%6,Nat.mod_lt _ (by decide)⟩

structure State where
  z : Nat
  x : Nat
  a : Nat
deriving DecidableEq

def lowZ (s : State) : Nat := (s.z+s.a)%10
def lowX (s : State) : Nat := (s.x+(s.z+s.a)/10)%10
def highX (p : Phase) (s : State) : Nat := (s.x+uniform p.val/10)%10
def highZ (p : Phase) (s : State) : Nat :=
  (s.z+(s.x+uniform p.val/10)/10)%10

/-- The known right column and its right neighbor both equal uniform p. -/
def Valid (p : Phase) (s : State) : Prop :=
  s.z≤18 ∧ s.x≤18 ∧ s.a≤1 ∧
    (uniform p.val+(s.x+(s.z+s.a)/10)/10)%10+
      (if p.val%2=0 then highX p s
        else (uniform p.val+uniform p.val/10)%10)=uniform (p.val+1)
instance (p : Phase) (s : State) : Decidable (Valid p s) := by
  unfold Valid
  infer_instance

def nextX (p : Phase) (s : State) : Nat :=
  lowX s+(if p.val%2=0 then highZ p s else highX p s)
def nextZ (p : Phase) (s : State) (d : Nat) : Nat :=
  lowZ s+(if p.val%2=0 then d else highZ p s)

def Edge (p : Phase) (s u : State) : Prop :=
  Valid p s ∧ Valid (next p) u ∧
    ∃ d, d<10 ∧ u.x=nextX p s ∧ u.z=nextZ p s d

/-- The two parameterized three-row interval implications. -/
def Turns (b0 b1 b2 : Nat) : Prop :=
  (10<=b0 -> b0<=14 -> b1=2*(b0-10) -> 2*(b0-10)+1<=b2) ∧
  (4<=b0 -> b0<=8 -> b1=2*b0+2 -> b2<=2*b0+1)

instance (b0 b1 b2 : Nat) : Decidable (Turns b0 b1 b2) := by
  unfold Turns
  infer_instance

/-- The exact five-row implication, with its small initial coefficient. -/
def FourStepTurns (b0 b1 b2 b3 b4 : Nat) : Prop :=
  b0<=1 -> b1=2*b0+2 -> b2=2*b0+2 -> b3=4*b0+4 -> 4*b0+5<=b4

instance (b0 b1 b2 b3 b4 : Nat) :
    Decidable (FourStepTurns b0 b1 b2 b3 b4) := by
  unfold FourStepTurns
  infer_instance

/-- Both overlapping old edges and both-column three-row odd filters. -/
def ThreeRowArrow (p : Phase) (s u v : State) : Prop :=
  Edge p s u ∧ Edge (next p) u v ∧
    (p.val%2=1 -> Turns s.z u.z v.z ∧ Turns s.x u.x v.x)

/-- Four consecutive old edges, all three overlapping three-row checks,
and both five-row filters at the actual starting phase. Requiring this
at every cyclic phase retains every odd-start filter, including wraps. -/
def FilteredWindow (p : Phase) (s0 s1 s2 s3 s4 : State) : Prop :=
  ThreeRowArrow p s0 s1 s2 ∧
  ThreeRowArrow (next p) s1 s2 s3 ∧
  ThreeRowArrow (next (next p)) s2 s3 s4 ∧
  (p.val%2=1 ->
    FourStepTurns s0.z s1.z s2.z s3.z s4.z ∧
    FourStepTurns s0.x s1.x s2.x s3.x s4.x)

def cycle (p : Phase) : State :=
  [⟨11,11,0⟩,⟨2,4,0⟩,⟨4,8,0⟩,⟨4,12,0⟩,⟨9,5,1⟩,⟨5,15,0⟩].getD
    p.val ⟨0,0,0⟩

def cycleDigit (p : Phase) : Nat := [1,0,0,0,5,0].getD p.val 0

/-- Exactly one six-state witness is evaluated. The three-row and five-row
windows include every modulo-six wrap; this is not a graph census. -/
private theorem arithmetic_checks : ∀ p : Phase,
    Valid p (cycle p) ∧ cycleDigit p<10 ∧
      (cycle (next p)).x=nextX p (cycle p) ∧
      (cycle (next p)).z=nextZ p (cycle p) (cycleDigit p) ∧
      (p.val%2=1 ->
        Turns (cycle p).z (cycle (next p)).z (cycle (next (next p))).z ∧
        Turns (cycle p).x (cycle (next p)).x (cycle (next (next p))).x) ∧
      (p.val%2=1 ->
        FourStepTurns (cycle p).z (cycle (next p)).z
          (cycle (next (next p))).z (cycle (next (next (next p)))).z
          (cycle (next (next (next (next p))))).z ∧
        FourStepTurns (cycle p).x (cycle (next p)).x
          (cycle (next (next p))).x (cycle (next (next (next p)))).x
          (cycle (next (next (next (next p))))).x) := by
  decide +kernel

theorem cycle_edges (p : Phase) : Edge p (cycle p) (cycle (next p)) :=
  ⟨(arithmetic_checks p).1, (arithmetic_checks (next p)).1,
    cycleDigit p, (arithmetic_checks p).2.1,
    (arithmetic_checks p).2.2.1, (arithmetic_checks p).2.2.2.1⟩

private theorem three_row_arrows (p : Phase) :
    ThreeRowArrow p (cycle p) (cycle (next p)) (cycle (next (next p))) :=
  ⟨cycle_edges p, cycle_edges (next p), (arithmetic_checks p).2.2.2.2.1⟩

theorem cycle_arrows (p : Phase) :
    FilteredWindow p (cycle p) (cycle (next p)) (cycle (next (next p)))
      (cycle (next (next (next p)))) (cycle (next (next (next (next p))))) :=
  ⟨three_row_arrows p, three_row_arrows (next p),
    three_row_arrows (next (next p)), (arithmetic_checks p).2.2.2.2.2⟩

/-- The witness is nonreference at phase0; phases1 and2 do agree. -/
theorem cycle_nonreference : (cycle ⟨0,by decide⟩).x≠uniform 0 := by
  decide +kernel

/-- A closed six-phase witness satisfying both families of filters. -/
theorem filtered_recurrent_cycle : ∃ W : Phase -> State,
    (∀ p, FilteredWindow p (W p) (W (next p)) (W (next (next p)))
      (W (next (next (next p)))) (W (next (next (next (next p)))))) ∧
    ∃ p, (W p).x≠uniform p.val :=
  ⟨cycle, cycle_arrows, ⟨⟨0,by decide⟩,cycle_nonreference⟩⟩

def phase (t : Nat) : Phase := ⟨t%6,Nat.mod_lt _ (by decide)⟩
def walk (t : Nat) : State := cycle (phase t)

private theorem phase_succ (t : Nat) : phase (t+1)=next (phase t) := by
  apply Fin.eq_of_val_eq
  change (t+1)%6=(t%6+1)%6
  simp only [Nat.add_mod,Nat.mod_mod]

theorem infinite_filtered_arrows (t : Nat) :
    FilteredWindow (phase t) (walk t) (walk (t+1)) (walk (t+1+1))
      (walk (t+1+1+1)) (walk (t+1+1+1+1)) := by
  simpa only [walk,phase_succ] using cycle_arrows (phase t)

/-- The same nonreference phase recurs at each exact multiple of six. -/
theorem recurrent_nonreference (k : Nat) : (walk (6*k)).x≠uniform (6*k) := by
  have hp : phase (6*k)=⟨0,by decide⟩ := by
    apply Fin.eq_of_val_eq
    simp only [phase,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
  have hu : uniform (6*k)=uniform 0 := by
    simp only [uniform,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
  simpa only [walk,hp,hu] using cycle_nonreference

#print axioms cycle_edges
#print axioms cycle_arrows
#print axioms cycle_nonreference
#print axioms filtered_recurrent_cycle
#print axioms infinite_filtered_arrows
#print axioms recurrent_nonreference
end UniformSixRelaxationProbe.FilteredCycle
