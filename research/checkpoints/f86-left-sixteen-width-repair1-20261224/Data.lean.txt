import P196.PeriodicCapReturn.Width
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Leading-prefix candidates for sixteen original LEFT edges.
The two inspected cells are consumed by the actual target-left crops at
edges7 and15. The omitted suffix is represented only by its own reverse
normalization exit. All coefficients in each inspected prefix are bounded.
No complete cap word or shorter temporal cycle is enumerated. -/
namespace PeriodicCapReturn.LeftRootSixteen
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier

set_option autoImplicit false
set_option Elab.async false

def inspectedWidth (t : Nat) : Nat :=
  if t<8 then 2 else if t<16 then 1 else 0

def admissible (t : Nat) : List (List Nat) :=
  ([[[8,3],[8,4],[8,5],[8,6],[8,7],[8,8],[8,9],[8,12],[8,13],[8,14],[8,15],[8,16],[8,17],[8,18],[17,3],[17,4],[17,5],[17,6],[17,7],[17,8],[17,12],[17,13],[17,14],[17,15],[17,16],[17,17],[17,18],[18,2],[18,3],[18,5],[18,7],[18,8],[18,11],[18,12],[18,14],[18,16],[18,17],[18,18]],[[12,11],[12,12],[12,13],[12,14],[12,15],[12,16],[12,17],[12,18],[13,11],[13,12],[13,14],[13,16],[13,17],[13,18],[17,1],[17,2],[17,3],[17,5],[17,6],[17,7],[17,8],[18,1],[18,2],[18,6],[18,7],[18,8]],[[6,3],[6,4],[6,5],[6,6],[6,7],[6,8],[6,9],[6,12],[6,13],[6,14],[6,15],[6,16],[6,17],[6,18],[8,4],[8,5],[8,6],[8,9],[8,13],[8,14],[8,15],[8,18],[15,3],[15,4],[15,5],[15,6],[15,7],[15,8],[15,12],[15,13],[15,14],[15,15],[15,16],[15,17],[15,18],[17,4],[17,5],[17,6],[17,13],[17,14],[17,15],[17,18]],[[10,9],[10,10],[10,11],[10,12],[10,13],[10,14],[10,15],[10,16],[10,17],[12,12],[12,13],[12,14],[12,17],[15,0],[15,1],[15,2],[15,3],[15,4],[15,5],[15,6],[15,7],[15,9],[17,2],[17,3],[17,7]],[[2,0],[2,1],[2,2],[2,4],[2,5],[2,6],[2,7],[2,10],[2,11],[2,13],[2,14],[2,15],[2,16],[6,6],[6,7],[6,9],[6,15],[6,16],[11,0],[11,1],[11,2],[11,4],[11,5],[11,6],[11,7],[11,9],[11,10],[11,11],[11,13],[11,14],[11,15],[11,16],[15,6],[15,7],[15,15],[15,16]],[[3,2],[3,3],[3,4],[3,6],[3,7],[3,8],[3,9],[7,12],[7,13],[7,16],[7,17],[7,18]],[[7,4],[7,5],[7,6],[7,7],[7,9],[7,13],[7,14],[7,15],[7,16],[7,18],[16,4],[16,5],[16,6],[16,7],[16,13],[16,14],[16,15],[16,16],[16,18]],[[8,11],[8,12],[8,13],[8,14],[8,16],[8,17],[8,18]],[[3],[4],[6],[7],[8],[12],[13],[15],[16],[17]],[[11],[12],[14],[15],[16]],[[3],[5],[9],[12],[14]],[[9],[11],[16]],[[0],[4],[13]],[[2],[6]],[[4],[13]],[[11]],[[]]] : List (List (List Nat))).getD t []

def rootPairs : List (List Nat) := admissible 0

def StepAdmissible (t : Nat) (P : List Nat) (b : Nat) : Prop :=
  let f := N76LiteralBridge.tableFrame (t%76)
  let e := N152CarrySeparation.exitCarry P.reverse b
  let out := prefixFrame f P b
  (if e=0 then f.prefix0 else f.prefix1)=true ∧
    out.take f.targetLeft.length=f.targetLeft ∧
    out.drop f.targetLeft.length∈admissible (t+1)

instance (t : Nat) (P : List Nat) (b : Nat) :
    Decidable (StepAdmissible t P b) := by
  unfold StepAdmissible
  infer_instance

def Backward (t : Nat) : Prop :=
  if t<8 then
    ∀ x y : Fin 19, ∀ b : Fin 2,
      StepAdmissible t [x.val,y.val] b.val →
        [x.val,y.val]∈admissible t
  else
    ∀ x : Fin 19, ∀ b : Fin 2,
      StepAdmissible t [x.val] b.val →
        [x.val]∈admissible t

instance (t : Nat) : Decidable (Backward t) := by
  unfold Backward
  split <;> infer_instance

end PeriodicCapReturn.LeftRootSixteen
