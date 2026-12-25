import P196.UniformCapGluing.RightPrefixThreeData
namespace N76RightPrefixThree.Table
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The same six-bit table entry, using the proved division presentation. -/
def divCode (row a b q : Nat) : Nat :=
  ((packedRows.getD row 0) / 2^(6*(a+19*b+361*q)))%64
def divRank (row a b q : Nat) : Nat := divCode row a b q/2
def divIncoming (row a b q : Nat) : Bool := decide (divCode row a b q%2=1)

theorem rowCode_eq_divCode (row a b q : Nat) :
    rowCode row a b q = divCode row a b q := by
  simp only [rowCode,divCode,Nat.shiftRight_eq_div_pow]
theorem rowRank_eq_divRank (row a b q : Nat) :
    rowRank row a b q = divRank row a b q := by
  simp only [rowRank,divRank,rowCode_eq_divCode]
theorem rowIncoming_eq_divIncoming (row a b q : Nat) :
    rowIncoming row a b q = divIncoming row a b q := by
  simp only [rowIncoming,divIncoming,rowCode_eq_divCode]

def DivKindEdge (k : Kind) (a b q x y z : Nat) : Prop :=
  (0<divRank k.source a b q → divIncoming k.source a b q=false →
    0<divRank k.target x y z ∧ divRank k.target x y z<divRank k.source a b q) ∧
  (0<divRank k.target x y z → divIncoming k.target x y z=true →
    0<divRank k.source a b q ∧ divRank k.source a b q<divRank k.target x y z)

instance (k : Kind) (a b q x y z : Nat) : Decidable (DivKindEdge k a b q x y z) := by
  unfold DivKindEdge
  infer_instance

theorem kindEdge_iff_div (k : Kind) (a b q x y z : Nat) :
    KindEdge k a b q x y z ↔ DivKindEdge k a b q x y z := by
  simp only [KindEdge,DivKindEdge,rowRank_eq_divRank,rowIncoming_eq_divIncoming]

def DivKindStep (k : Kind) (a b q e beta : Nat) : Prop :=
  match arithmeticStep3 k.high k.moving k.value a b q e beta with
  | none => True
  | some (x,y,z) => DivKindEdge k a b q x y z

instance (k : Kind) (a b q e beta : Nat) : Decidable (DivKindStep k a b q e beta) := by
  unfold DivKindStep
  split <;> infer_instance

theorem kindStep_iff_div (k : Kind) (a b q e beta : Nat) :
    KindStep k a b q e beta ↔ DivKindStep k a b q e beta := by
  simp only [KindStep,DivKindStep,kindEdge_iff_div]
  rfl

def DivKindChecked (k : Kind) : Prop :=
  ∀ (a b q : Fin 19) (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
    DivKindStep k a b q e beta

instance (k : Kind) : Decidable (DivKindChecked k) := by
  unfold DivKindChecked
  infer_instance

theorem kindChecked_of_div (k : Kind) (h : DivKindChecked k) : KindChecked k := by
  intro a b q e beta
  exact (kindStep_iff_div k a b q e beta).mpr (h a b q e beta)

#print axioms rowCode_eq_divCode
#print axioms kindStep_iff_div
#print axioms kindChecked_of_div
end N76RightPrefixThree.Table

