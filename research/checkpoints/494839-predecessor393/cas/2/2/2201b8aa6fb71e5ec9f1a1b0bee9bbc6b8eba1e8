import P196.W20ScalarT240.Terminal25TwoSevenLowExcludedAlgebra

namespace W20ScalarT240.Terminal25TwoSevenHighProfile
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev row26 := Terminal25TwoSevenLowExcluded.row26
abbrev row27 := Terminal25TwoSevenLowExcluded.row27
abbrev row28 := Terminal25TwoSevenLowExcluded.row28
abbrev row29 := Terminal25TwoSevenLowExcluded.row29
abbrev row30 := Terminal25TwoSevenLowExcluded.row30

def row31 (y : Fin 3) (a b c d e f : Fin 2) : List Nat :=
  (step 30 (row30 y a b c d e) f.val).take 6
def row32 (y : Fin 3) (a b c d e f g : Fin 2) : List Nat :=
  (step 31 (row31 y a b c d e f) g.val).take 6
def row33 (y : Fin 3) (a b c d e f g h : Fin 2) : List Nat :=
  (step 32 (row32 y a b c d e f g) h.val).take 5

def SourceFields (y a b c e t : Nat) : Prop :=
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=0 ∧ t=0) ∨
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=1 ∧ t=1) ∨
  (y=0 ∧ a=1 ∧ b=0 ∧ c=1 ∧ e=1 ∧ t=9) ∨
  (y=1 ∧ a=1 ∧ c=0 ∧ e=1 ∧ t=9) ∨
  (y=1 ∧ a=1 ∧ c=1 ∧ e=0 ∧ t=10) ∨
  (y=1 ∧ a=0 ∧ c=0 ∧ e=1 ∧ t=5)

def EntryProfile (y a b c e : Nat) (q30 : List Nat) : Prop :=
  q30.getD 5 0≤13 ∧
  q30=[15,4,5,9,18,q30.getD 5 0] ∧
  (q30.getD 5 0∈[0,1,5,9,10] →
    SourceFields y a b c e (q30.getD 5 0))

private def EntryGate (y : Fin 3) (a b c d e : Fin 2) : Prop :=
  ((row27 y a b).getD 6 0+c.val)/10=0 →
  ((row29 y a b c d).getD 5 0+e.val)/10=1 →
  EntryProfile y.val a.val b.val c.val e.val (row30 y a b c d e)

private noncomputable instance (y : Fin 3) (a b c d e : Fin 2) :
    Decidable (EntryGate y a b c d e) := by
  unfold EntryGate EntryProfile SourceFields
  infer_instance

private theorem entry_00 : ∀ b c d e : Fin 2, EntryGate 0 0 b c d e := by
  decide +kernel

private theorem entry_01 : ∀ b c d e : Fin 2, EntryGate 0 1 b c d e := by
  decide +kernel

private theorem entry_10 : ∀ b c d e : Fin 2, EntryGate 1 0 b c d e := by
  decide +kernel

private theorem entry_11 : ∀ b c d e : Fin 2, EntryGate 1 1 b c d e := by
  decide +kernel

private theorem entry_20 : ∀ b c d e : Fin 2, EntryGate 2 0 b c d e := by
  decide +kernel

private theorem entry_21 : ∀ b c d e : Fin 2, EntryGate 2 1 b c d e := by
  decide +kernel

private theorem values3 : ∀ y : Fin 3, y=0 ∨ y=1 ∨ y=2 := by
  decide +kernel
private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem entry_certificate (y : Fin 3) (a b c d e : Fin 2)
    (low27 : ((row27 y a b).getD 6 0+c.val)/10=0)
    (high29 : ((row29 y a b c d).getD 5 0+e.val)/10=1) :
    EntryProfile y.val a.val b.val c.val e.val (row30 y a b c d e) := by
  rcases values3 y with rfl | rfl | rfl <;> rcases bits2 a with rfl | rfl
  · exact entry_00 b c d e low27 high29
  · exact entry_01 b c d e low27 high29
  · exact entry_10 b c d e low27 high29
  · exact entry_11 b c d e low27 high29
  · exact entry_20 b c d e low27 high29
  · exact entry_21 b c d e low27 high29

def late31 (t : Fin 14) (f : Fin 2) : List Nat :=
  (step 30 [15,4,5,9,18,t.val] f.val).take 6
def late32 (t : Fin 14) (f g : Fin 2) : List Nat :=
  (step 31 (late31 t f) g.val).take 6
def late33 (t : Fin 14) (f g h : Fin 2) : List Nat :=
  (step 32 (late32 t f g) h.val).take 5

def RootPairs (w j : Nat) : Prop :=
  (w=4 ∧ j=0) ∨ (w=8 ∧ j=1) ∨ (w=9 ∧ j=0)

def LateCases (t f g : Nat) : Prop :=
  (t=0 ∧ g=1) ∨ (t=1 ∧ g=0) ∨ (t=5 ∧ g=1) ∨
  (t=9 ∧ f=1 ∧ g=1) ∨ (t=10 ∧ g=0)

def LateSelection (t f g h j : Nat) (q31 q32 q33 : List Nat) : Prop :=
  LateCases t f g ∧
  ((g=1 ∧ ((t=5 ∧ q31=[8,10,9,15,8,14]) ∨
      (t≠5 ∧ q31=[8,10,9,15,8,9])) ∧ q32=[18,1,0,11,18,9] ∧
      q33=[10,1,2,11,8+h] ∧ h+j=1) ∨
   (g=0 ∧ q31=[8,10,9,15,8,10] ∧ q32=[18,1,0,11,18,0] ∧
      q33=[10,1,2,11,9] ∧ j=0))

private def LateGate (t : Fin 14) (f g h j : Fin 2) : Prop :=
  ((late31 t f).getD 5 0+g.val)/10=1 →
  RootPairs ((late33 t f g h).getD 4 0) j.val →
  LateSelection t.val f.val g.val h.val j.val
    (late31 t f) (late32 t f g) (late33 t f g h)

private noncomputable instance (t : Fin 14) (f g h j : Fin 2) :
    Decidable (LateGate t f g h j) := by
  unfold LateGate RootPairs LateSelection LateCases
  infer_instance

private theorem late_00 : ∀ f g h j : Fin 2, LateGate 0 f g h j := by
  decide +kernel

private theorem late_01 : ∀ f g h j : Fin 2, LateGate 1 f g h j := by
  decide +kernel

private theorem late_02 : ∀ f g h j : Fin 2, LateGate 2 f g h j := by
  decide +kernel

private theorem late_03 : ∀ f g h j : Fin 2, LateGate 3 f g h j := by
  decide +kernel

private theorem late_04 : ∀ f g h j : Fin 2, LateGate 4 f g h j := by
  decide +kernel

private theorem late_05 : ∀ f g h j : Fin 2, LateGate 5 f g h j := by
  decide +kernel

private theorem late_06 : ∀ f g h j : Fin 2, LateGate 6 f g h j := by
  decide +kernel

private theorem late_07 : ∀ f g h j : Fin 2, LateGate 7 f g h j := by
  decide +kernel

private theorem late_08 : ∀ f g h j : Fin 2, LateGate 8 f g h j := by
  decide +kernel

private theorem late_09 : ∀ f g h j : Fin 2, LateGate 9 f g h j := by
  decide +kernel

private theorem late_10 : ∀ f g h j : Fin 2, LateGate 10 f g h j := by
  decide +kernel

private theorem late_11 : ∀ f g h j : Fin 2, LateGate 11 f g h j := by
  decide +kernel

private theorem late_12 : ∀ f g h j : Fin 2, LateGate 12 f g h j := by
  decide +kernel

private theorem late_13 : ∀ f g h j : Fin 2, LateGate 13 f g h j := by
  decide +kernel

private theorem values14 : ∀ t : Fin 14,
    t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 := by
  decide +kernel

theorem late_certificate (t : Fin 14) (f g h j : Fin 2)
    (high31 : ((late31 t f).getD 5 0+g.val)/10=1)
    (future : RootPairs ((late33 t f g h).getD 4 0) j.val) :
    LateSelection t.val f.val g.val h.val j.val
      (late31 t f) (late32 t f g) (late33 t f g h) := by
  rcases values14 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact late_00 f g h j high31 future
  · exact late_01 f g h j high31 future
  · exact late_02 f g h j high31 future
  · exact late_03 f g h j high31 future
  · exact late_04 f g h j high31 future
  · exact late_05 f g h j high31 future
  · exact late_06 f g h j high31 future
  · exact late_07 f g h j high31 future
  · exact late_08 f g h j high31 future
  · exact late_09 f g h j high31 future
  · exact late_10 f g h j high31 future
  · exact late_11 f g h j high31 future
  · exact late_12 f g h j high31 future
  · exact late_13 f g h j high31 future

def SourceSelection (y a b c e f g : Nat) : Prop :=
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=0 ∧ g=1) ∨
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=1 ∧ g=0) ∨
  (y=0 ∧ a=1 ∧ b=0 ∧ c=1 ∧ e=1 ∧ f=1 ∧ g=1) ∨
  (y=1 ∧ a=1 ∧ c=0 ∧ e=1 ∧ f=1 ∧ g=1) ∨
  (y=1 ∧ a=1 ∧ c=1 ∧ e=0 ∧ g=0) ∨
  (y=1 ∧ a=0 ∧ c=0 ∧ e=1 ∧ g=1)

private theorem late_values (t f g : Nat) (p : LateCases t f g) :
    t∈[0,1,5,9,10] := by
  rcases p with p | p | p | p | p <;> rcases p with ⟨rfl,_⟩ <;> simp

private theorem source_join (y a b c e f g t : Nat)
    (entry : SourceFields y a b c e t) (late : LateCases t f g) :
    SourceSelection y a b c e f g := by
  unfold SourceSelection
  rcases entry with entry | entry | entry | entry | entry | entry <;>
    rcases late with late | late | late | late | late <;> omega

theorem certificate (y : Fin 3) (a b c d e f g h j : Fin 2)
    (low27 : ((row27 y a b).getD 6 0+c.val)/10=0)
    (high29 : ((row29 y a b c d).getD 5 0+e.val)/10=1)
    (high31 : ((row31 y a b c d e f).getD 5 0+g.val)/10=1)
    (future : RootPairs ((row33 y a b c d e f g h).getD 4 0) j.val) :
    SourceSelection y.val a.val b.val c.val e.val f.val g.val ∧
    LateSelection ((row30 y a b c d e).getD 5 0) f.val g.val h.val j.val
      (row31 y a b c d e f) (row32 y a b c d e f g) (row33 y a b c d e f g h) := by
  have entry := entry_certificate y a b c d e low27 high29
  let t : Fin 14 := ⟨(row30 y a b c d e).getD 5 0,Nat.lt_succ_of_le entry.1⟩
  have same31 : row31 y a b c d e f=late31 t f :=
    congrArg (fun q : List Nat => (step 30 q f.val).take 6) entry.2.1
  have same32 : row32 y a b c d e f g=late32 t f g := by
    unfold row32 late32
    rw [same31]
  have same33 : row33 y a b c d e f g h=late33 t f g h := by
    unfold row33 late33
    rw [same32]
  have selected := late_certificate t f g h j
    (by simpa only [same31] using high31)
    (by simpa only [same33] using future)
  have values := late_values t.val f.val g.val selected.1
  have fields := entry.2.2 values
  have source := source_join y.val a.val b.val c.val e.val f.val g.val t.val fields selected.1
  refine ⟨source,?_⟩
  simpa only [same31,same32,same33] using selected

theorem source_ports (y a b c e f g : Nat) (p : SourceSelection y a b c e f g) :
    (y=0 ∧ a=1) ∨ (y=1 ∧ a=0) ∨ (y=1 ∧ a=1) := by
  rcases p with p | p | p | p | p | p <;> omega

theorem fifth33_values (t f g h j : Nat) (q31 q32 q33 : List Nat)
    (p : LateSelection t f g h j q31 q32 q33) (hb : h≤1) :
    q33.getD 4 0=8 ∨ q33.getD 4 0=9 := by
  rcases p.2 with one | zero
  · rw [one.2.2.2.1]
    change 8+h=8 ∨ 8+h=9
    omega
  · rw [zero.2.2.2.1]
    exact Or.inr rfl

theorem nine_pair : ∀ d : Fin 2,
    row29 0 1 0 1 d=[17,11,12,9,8,9] ∧
    row30 0 1 0 1 d 1=[15,4,5,9,18,9] := by
  decide +kernel

theorem low29_exit (l : Nat) (hl : l≤1) :
    (norm [17,11,12,9,8,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem low30_exit (l : Nat) (hl : l≤1) :
    (norm [15,4,5,9,18,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

def RefinedSourceSelection (y a b c e f g : Nat) : Prop :=
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=0 ∧ g=1) ∨
  (y=0 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=1 ∧ g=0) ∨
  (y=1 ∧ a=1 ∧ c=0 ∧ e=1 ∧ f=1 ∧ g=1) ∨
  (y=1 ∧ a=1 ∧ c=1 ∧ e=0 ∧ g=0) ∨
  (y=1 ∧ a=0 ∧ c=0 ∧ e=1 ∧ g=1)

theorem refine_source (y a b c e f g : Nat)
    (p : SourceSelection y a b c e f g)
    (blocked : y=0 → a=1 → b=0 → c=1 → e=1 → f=1 → g=1 → False) :
    RefinedSourceSelection y a b c e f g := by
  rcases p with arm | arm | arm | arm | arm | arm
  · exact Or.inl arm
  · exact Or.inr (Or.inl arm)
  · exact False.elim (blocked arm.1 arm.2.1 arm.2.2.1 arm.2.2.2.1
      arm.2.2.2.2.1 arm.2.2.2.2.2.1 arm.2.2.2.2.2.2)
  · exact Or.inr (Or.inr (Or.inl arm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl arm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr arm)))

#print axioms entry_certificate
#print axioms late_certificate
#print axioms certificate
#print axioms source_ports
#print axioms fifth33_values
#print axioms nine_pair
#print axioms low29_exit
#print axioms low30_exit
#print axioms refine_source
end W20ScalarT240.Terminal25TwoSevenHighProfile
