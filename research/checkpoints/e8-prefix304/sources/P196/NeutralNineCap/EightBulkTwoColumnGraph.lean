import P196.NeutralNineCap.EightBulkRotation
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! A necessary two-cell prefix graph for the original304-clock eight band.
The source reverse bit is shared by the complete prefix normalization.
The target bit is independent until that target becomes a source. The
actual target crop is retained, so a moving crop may leave the second
target coefficient unobserved. No cyclic count or cap existence is proved.
-/
namespace NeutralNineCap.EightBulkTwoColumnGraph

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.FrontierZeroCycle

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

structure State where
  x : Fin 19
  y : Fin 19
  b : Fin 2
  deriving DecidableEq

def clock (t : Nat) : Fin 304 :=
  ⟨t%304,Nat.mod_lt _ (by decide)⟩

/-- The next bit is deliberately absent from this one-edge equation.
Both source cells use the same source bit. Every original crop stays. -/
def Step (t : Fin 304) (s s' : State) : Prop :=
  prefixFrame (rightFrameAt t.val) (word t.val++[s.x.val,s.y.val]) s.b.val =
    ((rightFrameAt t.val).targetLeft++word (EightBulkRotation.next t.val)++
      [s'.x.val,s'.y.val]).take 10

instance (t : Fin 304) (s s' : State) : Decidable (Step t s s') := by
  unfold Step
  infer_instance

/- This is the elementary length proof already used by
EightBulkWidth.wordAt_length, specialized to word. Keeping it private
avoids importing the separate all-cut width/return interface. -/
private theorem word_length (t : Nat) : (word t).length=8 := by
  have hl : (if EightBulkRotation.phase t%2=0 then eightEven else eightOdd).length=8 := by
    split <;> rfl
  have hsmall : ¬ (8:Nat)≤1 := by decide
  simp only [word,List.rotateLeft,hl,hsmall,ite_false,List.length_append,
    List.length_drop,List.length_take]
  omega

private theorem word_clock (t : Nat) : word (t%304)=word t := by
  simp only [word,EightBulkRotation.shift,EightBulkRotation.phase,Nat.mod_mod]

private theorem frame_clock (t : Nat) : rightFrameAt (t%304)=rightFrameAt t := by
  have h76 : (t%304)%76=t%76 := by omega
  have hn : EightBulkRotation.next (t%304)=EightBulkRotation.next t := by
    unfold EightBulkRotation.next
    omega
  simp only [EightBulkRotation.rightFrameAt,EightBulkRotation.lowIn,
    EightBulkRotation.highA,EightBulkRotation.highWord,EightBulkRotation.highIn,
    EightBulkRotation.vPrev,word,EightBulkRotation.shift,EightBulkRotation.phase,
    hn,h76,Nat.mod_mod]

private theorem next_word_clock (t : Nat) :
    word (EightBulkRotation.next (t%304))=word (t+1) := by
  have hn : EightBulkRotation.next (t%304)=(t+1)%304 := by
    unfold EightBulkRotation.next
    omega
  rw [hn]
  exact word_clock (t+1)

private theorem take_target_ten (L W : List Nat) (hW : W.length=8)
    (x y : Nat) (U V : List Nat) :
    (L++(W++(x::y::U))++V).take 10=(L++W++[x,y]).take 10 := by
  have he : L++(W++(x::y::U))++V=(L++W++[x,y])++(U++V) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [he,List.take_append_of_le_length (by
    simp only [List.length_append,List.length_cons,List.length_nil,hW]
    omega)]

/-- Every complete actual edge with two displayed source and target cells
projects to Step at its true304-clock phase. T and U are arbitrary actual
tails, including empty lists. The source bit is exactly the reverse exit
of that SAME T under the actual physical high inlet. The target bit is
not asserted by this edge and must be bound when the target is used as a
source. This implication does not impose one-lap closure or any return. -/
theorem actual_prefix_step (t : Nat) (s s' : State) (T U : List Nat)
    (ha : Accept (rightFrameAt t)
      (word t++(s.x.val::s.y.val::T))
      (word (t+1)++(s'.x.val::s'.y.val::U)))
    (hb : exitCarry T.reverse (rightFrameAt t).highIn=s.b.val) :
    Step (clock t) s s' := by
  have he : (word t++[s.x.val,s.y.val])++T=word t++(s.x.val::s.y.val::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt t) (word t++[s.x.val,s.y.val]) T
  rw [he,ha.2.2.1] at hp
  have hl : (word t++[s.x.val,s.y.val]).length=10 := by
    simp only [List.length_append,List.length_cons,List.length_nil,word_length]
  rw [hl,take_target_ten _ _ (word_length (t+1)) _ _ _ _,hb] at hp
  change prefixFrame (rightFrameAt (t%304))
      (word (t%304)++[s.x.val,s.y.val]) s.b.val =
    ((rightFrameAt (t%304)).targetLeft++
      word (EightBulkRotation.next (t%304))++[s'.x.val,s'.y.val]).take 10
  rw [frame_clock t,word_clock t,next_word_clock t]
  exact hp.symm

#print axioms actual_prefix_step

end NeutralNineCap.EightBulkTwoColumnGraph
