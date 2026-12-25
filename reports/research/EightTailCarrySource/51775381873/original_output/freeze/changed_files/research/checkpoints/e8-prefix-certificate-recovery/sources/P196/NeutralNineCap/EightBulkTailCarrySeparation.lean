import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Full physical return imposes a spatial carry-class obstruction.
The accepted ten-step coalescence and no-304-return theorems are reused.
A carry class records the responses to both binary incoming carries.
Any reference-prefix completion must change an actual omitted-tail
carry class somewhere in every ten-edge window between adjacent laps.

No class invariance, reference-head rigidity, or arbitrary-tail exclusion
is assumed or proved. All original full 304*k edges and physical guards
remain. No finite graph, rank table, or normalization census is evaluated.
-/
namespace NeutralNineCap.EightBulkTailCarrySeparation

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "savedTailCarryEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "savedTailCarryWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "savedTailCarryPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "savedTailCarrySchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

/-- For coefficients at most18, these are exactly reset0, transmit9,
and reset1. Both possible binary inputs are retained. -/
def carryResponse (a : Nat) : Nat × Nat := (a/10,(a+1)/10)

private theorem trace_eq_of_responses (A B : List Nat) (c : Nat)
    (hc : c≤1) (hA : ∀ a ∈ A, a≤18)
    (hm : A.map carryResponse=B.map carryResponse) :
    trace A c=trace B c := by
  induction A generalizing B c with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B => cases hm
  | cons a A ih =>
    cases B with
    | nil => cases hm
    | cons b B =>
      simp only [List.map_cons,List.cons.injEq] at hm
      have h0 : a/10=b/10 := congrArg Prod.fst hm.1
      have h1 : (a+1)/10=(b+1)/10 := congrArg Prod.snd hm.1
      have he : (a+c)/10=(b+c)/10 := by
        have hb : c=0 ∨ c=1 := by omega
        rcases hb with rfl|rfl
        · simpa only [Nat.add_zero] using h0
        · exact h1
      have ha := hA a (by simp)
      have hnext : (a+c)/10≤1 := by omega
      have ht : ∀ x ∈ A, x≤18 := fun x hx => hA x (by simp [hx])
      change c::trace A ((a+c)/10)=c::trace B ((b+c)/10)
      rw [← he]
      exact congrArg (List.cons c) (ih B ((a+c)/10) hnext ht hm.2)

/-- Exact bounded coefficient classes, proved arithmetically without
a new finite table. -/
theorem carry_response_eq_iff (a b : Nat) (ha : a≤18) (hb : b≤18) :
    carryResponse a=carryResponse b ↔
      (a≤8 ∧ b≤8) ∨ (a=9 ∧ b=9) ∨ (10≤a ∧ 10≤b) := by
  constructor
  · intro he
    have h0 : a/10=b/10 := congrArg Prod.fst he
    have h1 : (a+1)/10=(b+1)/10 := congrArg Prod.snd he
    omega
  · intro he
    apply Prod.ext
    · change a/10=b/10
      rcases he with he|he|he <;> omega
    · change (a+1)/10=(b+1)/10
      rcases he with he|he|he <;> omega

/-- Complete row at the original full period, including the fixed bulk. -/
def completeRow (k : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  word t ++ periodicRow (304*k) R t

private def MatchedCarryWindow (k : Nat) (R : Nat → List Nat) (s : Nat) : Prop :=
  ∀ i, i<10 →
    trace (completeRow k R (s+i)) (rightFrameAt (s+i)).lowIn =
      trace (completeRow k R (s+i+304)) (rightFrameAt (s+i)).lowIn ∧
    trace (completeRow k R (s+i)).reverse (rightFrameAt (s+i)).highIn =
      trace (completeRow k R (s+i+304)).reverse (rightFrameAt (s+i)).highIn

/- The four local adapters below retain the exact accepted generic
N228CarryHistory proof bodies. No First228 premise is transported. -/
private def pickedFrame
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A : List Nat) : N152CarrySeparation.Frame :=
  { li := f.lowIn
    hi := f.highIn
    cut := f.targetLeft.length
    lowTail := if exitCarry A f.lowIn=0 then f.lowHead0 else f.lowHead1
    highPrefix := if exitCarry A.reverse f.highIn=0 then f.highLeft0 else f.highLeft1
    highTail := if exitCarry A f.lowIn=0 then f.highRight0 else f.highRight1 }

private theorem accepted_as_next
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A X : List Nat) (ha : Accept f A X) (hw : X.length=A.length) :
    X = N152CarrySeparation.next (pickedFrame f A) A := by
  change X = ((frameWindow f A).drop f.targetLeft.length).take A.length
  rw [ha.2.2.1, List.append_assoc, List.drop_left, ← hw, List.take_left]

private theorem paired_of_actual_traces
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A B X Y : List Nat) (ha : Accept f A X) (hb : Accept f B Y)
    (hx : X.length=A.length) (hy : Y.length=B.length)
    (hl : trace A f.lowIn=trace B f.lowIn)
    (hh : trace A.reverse f.highIn=trace B.reverse f.highIn) :
    Paired (pickedFrame f A) A B X Y := by
  have hlen : A.length=B.length := by
    have h := congrArg List.length hl
    simp only [trace_length] at h
    omega
  have hle : exitCarry A f.lowIn=exitCarry B f.lowIn := by
    have h := congrArg traceExit hl
    simpa only [traceExit_eq] using h
  have hhe : exitCarry A.reverse f.highIn=exitCarry B.reverse f.highIn := by
    have h := congrArg traceExit hh
    simpa only [traceExit_eq] using h
  have hf : pickedFrame f A=pickedFrame f B := by
    simp only [pickedFrame, hle, hhe]
  refine ⟨hlen,hl,hh,accepted_as_next f A X ha hx,?_⟩
  rw [hf]
  exact accepted_as_next f B Y hb hy

private theorem picked_aligned_of_shape
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A : List Nat)
    (h0 : f.highLeft0=[]) (h1 : f.highLeft1=[])
    (hL0 : f.lowHead0.length=f.highRight0.length)
    (hL1 : f.lowHead1.length=f.highRight1.length) :
    N152CarrySeparation.aligned (pickedFrame f A) := by
  refine ⟨?_,?_⟩
  · simp only [pickedFrame,h0,h1,ite_self]
  · by_cases h : exitCarry A f.lowIn=0
    · simpa only [pickedFrame,h,ite_true] using hL0
    · simpa only [pickedFrame,h,ite_false] using hL1


private theorem physical_edge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    Accept (rightFrameAt t) (completeRow k R t) (completeRow k R (t+1)) := by
  exact savedTailCarryEdge k R hk h t

private theorem complete_length (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    (completeRow k R t).length = 8+(R 0).length := by
  simp only [completeRow,List.length_append,(savedTailCarryPorts t).1,
    savedTailCarryWidth k R hk h t]

private theorem next_lap_edge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    Accept (rightFrameAt t) (completeRow k R (t+304))
      (completeRow k R (t+1+304)) := by
  have ha := physical_edge k R hk h (t+304)
  have hc : (t+304)%304=t%304 := by omega
  have hf := existingEightCutFrameCongr (t+304) t hc
  have hn : t+304+1=t+1+304 := by omega
  rw [hf,hn] at ha
  exact ha

private theorem every_odd_aligned (A : List Nat) (t : Nat) (ht : t%2=1) :
    N152CarrySeparation.aligned (pickedFrame (rightFrameAt t) A) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hs := (savedTailCarrySchedule
    (show Fin 304 from ⟨t%304,Nat.mod_lt _ (by decide)⟩)).2.2.1
  have h76 : (t%304)%76=t%76 := by omega
  have hp : EightBulkRotation.phase (t%304)%2=1 := by
    unfold EightBulkRotation.phase
    omega
  change (tableFrame ((t%304)%76)).highLeft0.length=1-EightBulkRotation.phase (t%304)%2 at hs
  rw [h76,hp] at hs
  have h0 : (tableFrame (t%76)).highLeft0.length=0 := by simpa using hs
  have hR0 : (tableFrame (t%76)).highRight0.length=1 := by
    have hsum := hf.highSum
    omega
  have hR1 : (tableFrame (t%76)).highRight1.length=1 := by
    rw [hf.highRight]
    exact hR0
  apply picked_aligned_of_shape
  · simp only [rightFrameAt,PeriodicCapGluing.rightFrame,h0,List.replicate_zero]
  · simp only [rightFrameAt,PeriodicCapGluing.rightFrame,h0,List.replicate_zero]
  · change (tableFrame (t%76)).lowHead0.length=(tableFrame (t%76)).highRight0.length
    exact hf.lowHead0.trans hR0.symm
  · change (tableFrame (t%76)).lowHead1.length=(tableFrame (t%76)).highRight1.length
    exact hf.lowHead1.trans hR1.symm

private theorem equal_targets
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (A X Y : List Nat) (hx : Accept f A X) (hy : Accept f A Y) : X=Y := by
  have hw := hx.2.2.1.symm.trans hy.2.2.1
  have hl := (List.append_inj' hw rfl).1
  exact (List.append_inj hl rfl).2


private theorem equal_propagates (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat) (hs : completeRow k R s=completeRow k R (s+304)) :
    ∀ n, completeRow k R (s+n)=completeRow k R (s+n+304) := by
  intro n
  induction n with
  | zero => simpa only [Nat.add_zero] using hs
  | succ n ih =>
    have ha := physical_edge k R hk h (s+n)
    have hb := next_lap_edge k R hk h (s+n)
    rw [← ih] at hb
    simpa only [Nat.add_assoc] using equal_targets _ _ _ _ ha hb

private theorem window_coalesces (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat) (hm : MatchedCarryWindow k R s) :
    completeRow k R (s+10)=completeRow k R (s+10+304) := by
  let A := fun i => completeRow k R (s+i)
  let B := fun i => completeRow k R (s+i+304)
  let F := fun i => pickedFrame (rightFrameAt (s+i)) (A i)
  have hp : ∀ i, i<10 → Paired (F i) (A i) (B i) (A (i+1)) (B (i+1)) := by
    intro i hi
    apply paired_of_actual_traces
    · simpa only [A,Nat.add_assoc] using physical_edge k R hk h (s+i)
    · simpa only [B,Nat.add_assoc] using next_lap_edge k R hk h (s+i)
    · exact (complete_length k R hk h (s+(i+1))).trans
        (complete_length k R hk h (s+i)).symm
    · exact (complete_length k R hk h (s+(i+1)+304)).trans
        (complete_length k R hk h (s+i+304)).symm
    · exact (hm i hi).1
    · exact (hm i hi).2
  have hshape : ∀ j, j<5 →
      N152CarrySeparation.aligned (F (2*j)) ∨
      N152CarrySeparation.aligned (F (2*j+1)) := by
    intro j _
    by_cases ho : (s+2*j)%2=1
    · exact Or.inl (every_odd_aligned _ _ ho)
    · exact Or.inr (every_odd_aligned _ _ (by omega))
  have hlen : (A 10).length=(B 10).length := by
    exact (complete_length k R hk h (s+10)).trans
      (complete_length k R hk h (s+10+304)).symm
  exact ten_steps_coalesce F A B hp hshape hlen
    (physical_edge k R hk h (s+10)).1
    (physical_edge k R hk h (s+10+304)).1

/-- A coalesced pair supplies an actual single-lap return after a shift
by a multiple of304. The shorter return is derived from full-row equality
and deterministic physical acceptance, never assumed from periodicity. -/
private theorem single_lap_of_equal (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat) (hs : completeRow k R s=completeRow k R (s+304)) :
    ∃ S : Nat → List Nat, EightBulkMass.ReturningRightCaps 304 S := by
  let q := 304*s
  have hsq : s≤q := by dsimp [q]; omega
  have hq : s+(q-s)=q := by omega
  have he := equal_propagates k R hk h s hs (q-s)
  have hroot : completeRow k R q=completeRow k R (q+304) := by
    simpa only [hq] using he
  change word q++periodicRow (304*k) R q =
    word (q+304)++periodicRow (304*k) R (q+304) at hroot
  have hcap : periodicRow (304*k) R q=periodicRow (304*k) R (q+304) :=
    (List.append_inj hroot
      ((savedTailCarryPorts q).1.trans (savedTailCarryPorts (q+304)).1.symm)).2
  let S : Nat → List Nat := fun t => periodicRow (304*k) R (q+t)
  have hclose : S 304=S 0 := by
    simpa only [S,Nat.add_zero] using hcap.symm
  refine ⟨S,?_⟩
  intro t ht
  have ha := physical_edge k R hk h (q+t)
  have hc : (q+t)%304=t%304 := by
    dsimp [q]
    omega
  have hcn : (q+t+1)%304=(t+1)%304 := by omega
  have hf := existingEightCutFrameCongr (q+t) t hc
  have hw := existingEightCutWordCongr (q+t) t hc
  have hwn := existingEightCutWordCongr (q+t+1) (t+1) hcn
  change Accept (rightFrameAt (q+t))
    (word (q+t)++periodicRow (304*k) R (q+t))
    (word (q+t+1)++periodicRow (304*k) R (q+t+1)) at ha
  rw [hf,hw,hwn] at ha
  have ha' : Accept (rightFrameAt t) (word t++S t) (word (t+1)++S (t+1)) := by
    simpa only [S,Nat.add_assoc] using ha
  change Accept (rightFrameAt t) (word t++S t)
    (word (EightBulkRotation.next t)++S ((t+1)%304))
  rw [existingEightCutWordNext t]
  have hn : S ((t+1)%304)=S (t+1) := by
    by_cases hlast : t+1=304
    · rw [hlast,Nat.mod_self]
      exact hclose.symm
    · rw [Nat.mod_eq_of_lt (by omega : t+1<304)]
  rw [hn]
  exact ha'

private theorem no_matched_carry_window (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (s : Nat) :
    ¬ MatchedCarryWindow k R s := by
  intro hm
  have he := window_coalesces k R hk h s hm
  obtain ⟨S,hS⟩ := single_lap_of_equal k R hk h (s+10) he
  exact EightBulkMass.no_returning_right_caps304 S hS


/-- A complete returning cap cannot keep the same per-cell carry
responses across adjacent laps for ten consecutive edges. Coefficients
may vary within a response class; that weaker recurrence is excluded too. -/
theorem returning_response_window_separates (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (s : Nat) :
    ∃ i, i<10 ∧
      (periodicRow (304*k) R (s+i)).map carryResponse ≠
        (periodicRow (304*k) R (s+i+304)).map carryResponse := by
  classical
  apply Classical.byContradiction
  intro hn
  apply no_matched_carry_window k R hk h s
  intro i hi
  let t := s+i
  have hc : (periodicRow (304*k) R t).map carryResponse =
      (periodicRow (304*k) R (t+304)).map carryResponse := by
    apply Classical.byContradiction
    intro he
    exact hn ⟨i,hi,he⟩
  have hclock : (t+304)%304=t%304 := by omega
  have hw := existingEightCutWordCongr (t+304) t hclock
  have hm : (completeRow k R t).map carryResponse =
      (completeRow k R (t+304)).map carryResponse := by
    simp only [completeRow,List.map_append,hw,hc]
  have hA : ∀ a ∈ completeRow k R t, a≤18 := (physical_edge k R hk h t).1
  have hl : (rightFrameAt t).lowIn≤1 := low_in_le t
  have hh : (rightFrameAt t).highIn≤1 :=
    (table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn
  refine ⟨trace_eq_of_responses _ _ _ hl hA hm,?_⟩
  apply trace_eq_of_responses _ _ _ hh
  · intro a ha
    exact hA a (List.mem_reverse.mp ha)
  · simpa only [List.map_reverse] using congrArg List.reverse hm

/-- For the SAME full physical return with the reference four-cell
prefix in every row, the required response-class change occurs in the
actual omitted tail. No independent inlet equality is added: all inlet
and exit bits continue to be those of the actual complete cap.
This excludes lap-stationary tail response classes, not arbitrary tails. -/
theorem reference_tail_response_window_separates
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hp : ∀ t, (periodicRow (304*k) R t).take 4=(word t).take 4)
    (s : Nat) :
    ∃ i, i<10 ∧
      ((periodicRow (304*k) R (s+i)).drop 4).map carryResponse ≠
        ((periodicRow (304*k) R (s+i+304)).drop 4).map carryResponse := by
  obtain ⟨i,hi,hne⟩ := returning_response_window_separates k R hk h s
  refine ⟨i,hi,?_⟩
  intro ht
  apply hne
  let A := periodicRow (304*k) R (s+i)
  let B := periodicRow (304*k) R (s+i+304)
  change (A.drop 4).map carryResponse=(B.drop 4).map carryResponse at ht
  have hclock : (s+i+304)%304=(s+i)%304 := by omega
  have hw := existingEightCutWordCongr (s+i+304) (s+i) hclock
  have hprefix : A.take 4=B.take 4 := by
    calc
      A.take 4=(word (s+i)).take 4 := hp (s+i)
      _=(word (s+i+304)).take 4 := congrArg (List.take 4) hw.symm
      _=B.take 4 := (hp (s+i+304)).symm
  calc
    A.map carryResponse=(A.take 4++A.drop 4).map carryResponse :=
      congrArg (List.map carryResponse) (List.take_append_drop 4 A).symm
    _=(B.take 4++B.drop 4).map carryResponse := by
      simp only [List.map_append,hprefix,ht]
    _=B.map carryResponse :=
      congrArg (List.map carryResponse) (List.take_append_drop 4 B)

#print axioms carry_response_eq_iff
#print axioms returning_response_window_separates
#print axioms reference_tail_response_window_separates

end NeutralNineCap.EightBulkTailCarrySeparation
