import P196.Bands.Interfaces.InterfaceDictionary.Extensional

/-! The phase list explicitly retains distinct non9 tails. Actual bulk
updates supply the next phase; distinctness is not silently assumed for
arbitrary independent starting bands. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

structure Phases (p : Nat) where
  positive : 0<p
  A : Nat → Nat
  B : Nat → Nat
  legalA : ∀ j,j<p → A j≤18 ∧ A j≠9
  legalB : ∀ j,j<p → B j≤18 ∧ B j≠9
  distinct : ∀ j,j<p → A j≠B j
  nextA : ∀ j,j<p → phase (A j)=A ((j+1)%p)
  nextB : ∀ j,j<p → phase (B j)=B ((j+1)%p)

def AtPhase {p : Nat} (F : Phases p) (j : Nat) (o : Bool) (u : Profile) : Prop :=
  u.low=tailLow (F.A j) (F.B j) o ∧ u.high=tailHigh (F.A j) (F.B j) o

theorem phase_distinct {p : Nat} (F : Phases p) (j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) : u.low≠u.high := by
  rw [h.1,h.2]
  have hh:=F.distinct j hj
  cases o <;> simp only [tailLow,tailHigh,Bool.false_eq_true,Bool.true_eq,if_false,if_true]
  · exact hh
  · exact hh.symm

theorem phase_update {p : Nat} (F : Phases p) (j : Nat) (hj : j<p)
    (o : Bool) (u : Profile) (h : AtPhase F j o u) (d : Bool) :
    AtPhase F ((j+1)%p) o (u.update d) := by
  change phase u.low=tailLow (F.A ((j+1)%p)) (F.B ((j+1)%p)) o ∧
    phase u.high=tailHigh (F.A ((j+1)%p)) (F.B ((j+1)%p)) o
  rw [h.1,h.2]
  cases o <;>
    simp only [tailLow,tailHigh,Bool.false_eq_true,Bool.true_eq,if_false,if_true,
      F.nextA j hj,F.nextB j hj,and_self]

theorem phase_ext {p : Nat} (F : Phases p) (j : Nat) (o : Bool)
    (u v : Profile) (he : u.row=v.row) (h : AtPhase F j o u) : AtPhase F j o v := by
  have ht:=row_equal_tails u v he
  exact ⟨ht.1.symm.trans h.1,ht.2.symm.trans h.2⟩

def stateRow {p : Nat} (F : Phases p) (s : State) : Row :=
  decode (tailLow (F.A s.1) (F.B s.1) s.2.1)
    (tailHigh (F.A s.1) (F.B s.1) s.2.1) s.2.2

theorem phase_core_reconstruction {p : Nat} (F : Phases p) (j : Nat) (o : Bool)
    (u : Profile) (h : AtPhase F j o u) (hd : u.low≠u.high) :
    u.row=shiftRow (canonicalCut u hd) (stateRow F (j,o,coreWord u hd)) := by
  have hh:=core_reconstruction u hd
  simpa only [stateRow,h.1,h.2] using hh

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.phase_distinct
#print axioms PaperInterfaceDictionary.phase_update
#print axioms PaperInterfaceDictionary.phase_core_reconstruction
