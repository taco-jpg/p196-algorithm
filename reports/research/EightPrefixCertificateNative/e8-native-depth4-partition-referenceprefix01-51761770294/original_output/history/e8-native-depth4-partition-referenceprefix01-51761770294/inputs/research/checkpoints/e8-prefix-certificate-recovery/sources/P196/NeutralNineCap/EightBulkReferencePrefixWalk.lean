import P196.NeutralNineCap.EightBulkPeriodicPrefixErasure

/-! A common four-cell prefix of the original rotating word, with the
actual carry of that SAME word's omitted suffix. The accepted bulk step,
clock and port facts are reused. Only the new doubled-prefix normalizer
composition is finite (2 parities * 8 rotations * 2 incoming bits).
No complete physical-cap acceptance or retained-domain membership is
asserted. Every original304*k period is preserved. -/
namespace NeutralNineCap.EightBulkReferencePrefixWalk

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPeriodicPrefixErasure
open NeutralNineCap.EightBulkTwoColumnGraph (clock)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

macro "savedReferenceTile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tile))
macro "savedReferenceLowIn" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileLowIn))
macro "savedReferenceHighIn" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileHighIn))
macro "savedReferenceLowWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileLowWord))
macro "savedReferenceHighWord" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileHighWord))
macro "savedReferenceOutput" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.tileOutput))
macro "savedReferencePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "savedReferenceSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

def referenceRows (t : Nat) : List Nat := (word t).take 4

def referenceInlet (t : Nat) : Nat :=
  exitCarry ((word t).drop 4).reverse (rightFrameAt t).highIn

/-- The new local composition contains no clock or target-word tests.
The accepted tile definitions and normalizer functions are used exactly. -/
private theorem normalization_composition :
    ∀ p : Fin 2, ∀ r : Fin 8, ∀ c : Fin 2,
    let W := savedReferenceTile p.val r.val
    let O := savedReferenceOutput p.val r.val
    List.zipWith (·+·)
      (digits (W++W.take 4) (savedReferenceLowIn p.val r.val))
      (List.replicate (1-p.val)
        ((savedReferenceHighWord p.val r.val).getLast?.getD 0)++
        (digits (W++W.take 4).reverse
          (exitCarry (W.drop 4).reverse c.val)).reverse) =
      (O++O).take 12 := by
  decide +kernel

private theorem cons_of_length (L : List Nat) (n : Nat)
    (h : L.length=n+1) :
    ∃ a T, L=a::T ∧ T.length=n := by
  cases L with
  | nil => simp only [List.length_nil] at h; omega
  | cons a T =>
      refine ⟨a,T,rfl,?_⟩
      simp only [List.length_cons] at h
      omega

/-- A structural crop identity for arbitrary eight-cell output values. -/
private theorem repeat_crop (O : List Nat) (hO : O.length=8)
    (m : Nat) (hm : m<2) :
    (O++O).take 12 =
      (List.replicate m ((O.rotateLeft m).getLast?.getD 0)++
        O.rotateLeft m++(O.rotateLeft m).take 4).take 12 := by
  obtain ⟨a,O,rfl,h7⟩ := cons_of_length O 7 hO
  obtain ⟨b,O,rfl,h6⟩ := cons_of_length O 6 h7
  obtain ⟨c,O,rfl,h5⟩ := cons_of_length O 5 h6
  obtain ⟨d,O,rfl,h4⟩ := cons_of_length O 4 h5
  obtain ⟨e,O,rfl,h3⟩ := cons_of_length O 3 h4
  obtain ⟨f,O,rfl,h2⟩ := cons_of_length O 2 h3
  obtain ⟨g,O,rfl,h1⟩ := cons_of_length O 1 h2
  obtain ⟨h,O,rfl,h0⟩ := cons_of_length O 0 h1
  have hz : O=[] := List.length_eq_zero_iff.mp h0
  subst O
  have hm' : m=0 ∨ m=1 := by omega
  rcases hm' with rfl|rfl <;> rfl

private theorem rows_length (t : Nat) : (referenceRows t).length=4 := by
  simp only [referenceRows,List.length_take,existingPrefixWordLength]
  rfl

private theorem frame_inlet_bound (t : Nat) : (rightFrameAt t).highIn≤1 := by
  exact (table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn

private theorem prefix_normalization (t : Fin 304) :
    prefixFrame (rightFrameAt t.val) (word t.val++referenceRows t.val)
      (referenceInlet t.val) =
        (interiorOutput t.val++interiorOutput t.val).take 12 := by
  let p : Fin 2 := ⟨phase t.val%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t.val,Nat.mod_lt _ (by decide)⟩
  let c : Fin 2 := ⟨(rightFrameAt t.val).highIn,by
    have hb := frame_inlet_bound t.val
    omega⟩
  have h := normalization_composition p r c
  let O : List Nat := List.zipWith (·+·) (lowWord t.val)
    (if 1-phase t.val%2=0 then highWord t.val
      else highA t.val::(highWord t.val).dropLast)
  change List.zipWith (·+·)
      (digits (word t.val++referenceRows t.val) (lowIn t.val))
      (List.replicate (1-phase t.val%2) (highA t.val)++
        (digits (word t.val++referenceRows t.val).reverse
          (referenceInlet t.val)).reverse) =
      (O++O).take 12 at h
  have hl := (savedReferenceSchedule t).2.2.1
  simpa only [O,referenceRows,referenceInlet,prefixFrame,rightFrameAt,
    PeriodicCapGluing.rightFrame,ite_self,interiorOutput,hl] using h

private theorem output_length (t : Nat) : (interiorOutput t).length=8 := by
  unfold interiorOutput
  split <;> simp only [lowWord,highWord,digits_length,List.length_reverse,
    existingPrefixWordLength,List.length_zipWith,List.length_cons,List.length_dropLast] <;> rfl

/-- The actual target word and target crop come from the previously
accepted original_bulk_step, rather than a new304-edge target table. -/
private theorem reference_step (t : Fin 304) :
    Step t (referenceRows t.val) (referenceRows (next t.val))
      (referenceInlet t.val) := by
  unfold Step
  rw [rows_length t.val]
  change prefixFrame (rightFrameAt t.val) (word t.val++referenceRows t.val)
      (referenceInlet t.val) =
    (List.replicate (tableFrame (t.val%76)).targetLeft.length
        ((word (next t.val)).getLast?.getD 0)++
      word (next t.val)++(word (next t.val)).take 4).take 12
  rw [prefix_normalization t]
  have h := repeat_crop (interiorOutput t.val) (output_length t.val)
    (tableFrame (t.val%76)).targetLeft.length (savedReferenceSchedule t).2.2.2
  rw [original_bulk_step t] at h
  exact h

private theorem rows_clock (t : Nat) :
    referenceRows (t%304)=referenceRows t := by
  unfold referenceRows
  rw [existingPrefixWordClock t]

private theorem inlet_clock (t : Nat) :
    referenceInlet (t%304)=referenceInlet t := by
  unfold referenceInlet
  rw [existingPrefixWordClock t,existingPrefixFrameClock t]

private theorem next_rows_clock (t : Nat) :
    referenceRows (next (t%304))=referenceRows (t+1) := by
  unfold referenceRows
  rw [existingPrefixNextWordClock t]

/-- The same functions satisfy every original edge and every full304*k
period. Positivity may be imposed by any physical-return consumer. -/
theorem reference_periodic_walk (k : Nat) :
    PeriodicPrefixWalk 4 k referenceRows referenceInlet := by
  refine ⟨?_,?_,?_⟩
  · intro t
    have hW : bounded (word t) := (savedReferencePorts t).2.2.2.1
    refine ⟨rows_length t,?_,?_⟩
    · intro x hx
      exact hW x (List.mem_of_mem_take hx)
    · exact exit_bound _ _ (frame_inlet_bound t)
        (fun x hx => hW x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  · intro t
    have h := reference_step (clock t)
    change Step (clock t) (referenceRows (t%304))
      (referenceRows (next (t%304))) (referenceInlet (t%304)) at h
    rw [rows_clock t,next_rows_clock t,inlet_clock t] at h
    exact h
  · intro t
    have hm : (t+304*k)%304=t%304 := by
      simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
        Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    constructor
    · calc
        referenceRows (t+304*k)=referenceRows ((t+304*k)%304) :=
          (rows_clock (t+304*k)).symm
        _=referenceRows (t%304) := congrArg referenceRows hm
        _=referenceRows t := rows_clock t
    · calc
        referenceInlet (t+304*k)=referenceInlet ((t+304*k)%304) :=
          (inlet_clock (t+304*k)).symm
        _=referenceInlet (t%304) := congrArg referenceInlet hm
        _=referenceInlet t := inlet_clock t

/-- Exact displayed data, independently of a retained-selector theorem. -/
theorem phase_one :
    referenceRows 1=[10,7,12,13] ∧ referenceInlet 1=1 ∧
    (rightFrameAt 1).highIn=0 := by
  decide +kernel

theorem reference_fourth_first23_counterexample (k : Nat) :
    PeriodicPrefixWalk 4 k referenceRows referenceInlet ∧ 1<23 ∧
    ((referenceRows 1).getLast?.getD 0+referenceInlet 1)/10≠
      (rightFrameAt 1).highIn := by
  refine ⟨reference_periodic_walk k,by decide,?_⟩
  rcases phase_one with ⟨hp,hb,he⟩
  rw [hp,hb,he]
  decide

/-- The third inlet is supplied by the same fourth row. The already
accepted erasure theorem preserves the entire original304*k period. -/
theorem reference_third_first23_counterexample (k : Nat) :
    PeriodicPrefixWalk 3 k (erasedRows referenceRows)
      (erasedInlet referenceRows referenceInlet) ∧ 1<23 ∧
    (((erasedRows referenceRows 1).getLast?.getD 0+
      erasedInlet referenceRows referenceInlet 1)/10≠
        (rightFrameAt 1).highIn) := by
  refine ⟨periodic_prefix_erasure 3 k referenceRows referenceInlet
    (reference_periodic_walk k),by decide,?_⟩
  rcases phase_one with ⟨hp,hb,he⟩
  change (((referenceRows 1).dropLast).getLast?.getD 0+
    ((referenceRows 1).getLast?.getD 0+referenceInlet 1)/10)/10≠
      (rightFrameAt 1).highIn
  rw [hp,hb,he]
  decide

#print axioms reference_periodic_walk
#print axioms phase_one
#print axioms reference_fourth_first23_counterexample
#print axioms reference_third_first23_counterexample

end NeutralNineCap.EightBulkReferencePrefixWalk
