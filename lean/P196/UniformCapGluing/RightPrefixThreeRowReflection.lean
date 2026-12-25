import P196.UniformCapGluing.RightPrefixThreeSmallReflection
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The same small lookup with its already selected literal row as an argument. -/
def codeFromRow (row : Array Nat) (a b q : Nat) : Nat :=
  row.getD q 0 / 64^(a+19*b) % 64

def edgeFromRows (source target : Array Nat) (a b q x y z : Nat) : Prop :=
  (0<codeFromRow source a b q/2 → decide (codeFromRow source a b q%2=1)=false →
    0<codeFromRow target x y z/2 ∧ codeFromRow target x y z/2<codeFromRow source a b q/2) ∧
  (0<codeFromRow target x y z/2 → decide (codeFromRow target x y z%2=1)=true →
    0<codeFromRow source a b q/2 ∧ codeFromRow source a b q/2<codeFromRow target x y z/2)

instance (source target : Array Nat) (a b q x y z : Nat) :
    Decidable (edgeFromRows source target a b q x y z) := by
  unfold edgeFromRows
  infer_instance

def stepFromRows (k : Kind) (source target : Array Nat) (a b q e beta : Nat) : Bool :=
  match arithmeticStep3 k.high k.moving k.value a b q e beta with
  | none => true
  | some (x,y,z) => decide (edgeFromRows source target a b q x y z)

theorem stepFromRows_eq_small (k : Kind) (a b q e beta : Nat) :
    stepFromRows k (ChunkProposal.rows.getD k.source #[])
      (ChunkProposal.rows.getD k.target #[]) a b q e beta =
      smallKindStepB k a b q e beta := by
  rfl

#print axioms stepFromRows_eq_small
end N76RightPrefixThree.Table
