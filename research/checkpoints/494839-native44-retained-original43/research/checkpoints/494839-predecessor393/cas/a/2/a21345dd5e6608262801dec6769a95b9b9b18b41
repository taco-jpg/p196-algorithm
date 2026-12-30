import P196.W20ScalarT240.Terminal49FourthFutureAlgebra
import P196.W20ScalarT240.Terminal49HistoryJoinAlgebra
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal49ThreeNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourcePairs (y a : Nat) : Prop :=
  (y,a)∈[(9,1),(11,0),(11,1),(12,0),(13,1),(14,0),(14,1)]

def q50 (y : Fin 19) (a : Fin 2) : List Nat :=
  Terminal49FourthFuture.row50 1 1 9 y a
def q51 (y : Fin 19) (a b : Fin 2) : List Nat :=
  Terminal49FourthFuture.row51 1 1 9 y a b
def q52 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  Terminal49FourthFuture.row52 1 1 9 y a b c
def q53 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  Terminal49FourthFuture.row53 1 1 9 y a b c d

def Selection (y a b c z e : Nat) : Prop :=
  (y=9 ∧ a=1 ∧ b=0 ∧ z=14+c ∧ e=1) ∨
  (y=11 ∧ a=0 ∧ c=1 ∧ z=10 ∧ e=0) ∨
  (y=11 ∧ a=1 ∧ z=11+c ∧ e=0) ∨
  (y=12 ∧ a=0 ∧ c=1 ∧ z=14 ∧ e=0) ∨
  (y=13 ∧ a=1 ∧ z=10+c ∧ e=1) ∨
  (y=14 ∧ a=0 ∧ c=0 ∧ z=12 ∧ e=1) ∨
  (y=14 ∧ a=1 ∧ b=0 ∧ z=14+c ∧ e=1)

def Profile (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (q50 y a).take 3=[0,8,9] ∧
  (q51 y a b).take 3=[6,8,17] ∧
  (q52 y a b c).take 3=[13,17,15] ∧
  (q53 y a b c d).take 2=[12,14] ∧
  (y.val+a.val)/10=1 ∧
  ((q50 y a).getD 3 0+b.val)/10=0 ∧
  ((q51 y a b).getD 3 0+c.val)/10=1 ∧
  Selection y.val a.val b.val c.val ((q53 y a b c d).getD 2 0)
    (((q52 y a b c).getD 3 0+d.val)/10)

private def Gate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  ((q53 y a b c d).getD 1 0,(q53 y a b c d).getD 2 0)∈
    Terminal53CarryDomain.pairDomain →
  Profile y a b c d

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y a b c d) := by
  unfold Gate Profile Selection
  infer_instance

/-- The existing correlated history selects the actual high branch. -/
theorem source_flags (u v x : Nat)
    (h : Terminal49HistoryJoin.JoinedThird u v x)
    (hsecond : 6+2*v-5*u=3) : u=1 ∧ v=1 ∧ x=9 := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩
  · omega
  · omega
  · exact ⟨rfl,rfl,rfl⟩

/-- This projects the already accepted FourthCover, without replaying its gate. -/
theorem source_pairs (y a z : Nat)
    (h : Terminal49FourthFuture.FourthCover 1 1 9 y a z) : SourcePairs y a := by
  have h' : (y,a)∈[(9,1),(11,0),(11,1),(12,0),(13,1),(14,0),(14,1)] ∧
      z∈[10,11,12,14,15] := by
    simpa [Terminal49FourthFuture.FourthCover] using h
  exact h'.1

private theorem cell_9_1 : ∀ b c d : Fin 2, Gate 9 1 b c d := by
  decide +kernel
private theorem cell_11_0 : ∀ b c d : Fin 2, Gate 11 0 b c d := by
  decide +kernel
private theorem cell_11_1 : ∀ b c d : Fin 2, Gate 11 1 b c d := by
  decide +kernel
private theorem cell_12_0 : ∀ b c d : Fin 2, Gate 12 0 b c d := by
  decide +kernel
private theorem cell_13_1 : ∀ b c d : Fin 2, Gate 13 1 b c d := by
  decide +kernel
private theorem cell_14_0 : ∀ b c d : Fin 2, Gate 14 0 b c d := by
  decide +kernel
private theorem cell_14_1 : ∀ b c d : Fin 2, Gate 14 1 b c d := by
  decide +kernel

/-- Seven new eight-cell implications join the same row53 pair to the old source pairs. -/
theorem certificate (y : Fin 19) (a b c d : Fin 2)
    (hsource : SourcePairs y.val a.val)
    (htarget : ((q53 y a b c d).getD 1 0,(q53 y a b c d).getD 2 0)∈
      Terminal53CarryDomain.pairDomain) : Profile y a b c d := by
  simp only [SourcePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hsource
  rcases hsource with ⟨hy,ha⟩ | ⟨hy,ha⟩ | ⟨hy,ha⟩ | ⟨hy,ha⟩ |
    ⟨hy,ha⟩ | ⟨hy,ha⟩ | ⟨hy,ha⟩
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_9_1 b c d htarget
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_11_0 b c d htarget
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_11_1 b c d htarget
  · have ey : y=(12 : Fin 19) := Fin.ext hy
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_12_0 b c d htarget
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_13_1 b c d htarget
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_14_0 b c d htarget
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst y; subst a
    exact cell_14_1 b c d htarget

#print axioms source_flags
#print axioms source_pairs
#print axioms certificate
end W20ScalarT240.Terminal49ThreeNine
