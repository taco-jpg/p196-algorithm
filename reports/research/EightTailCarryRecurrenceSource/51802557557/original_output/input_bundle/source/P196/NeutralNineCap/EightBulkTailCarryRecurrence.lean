import P196.NeutralNineCap.EightBulkTailCarrySeparation
import P196.NeutralNineCap.EightBulkPeriod

/-! Exact response-window coding for the SAME positive304*k physical return.
The fixed TailCarrySeparation source is a pending dependency. This successor
uses its generic adapters and the accepted arbitrary-lap Period endpoint.
Matching response windows derive actual complete-row equality and a genuine
closing edge; no shortened period or independently chosen tail is assumed.
No arbitrary-width exclusion, returned-cap existence, or class recurrence
is asserted. The original0dcc source remains unchanged.
-/
namespace NeutralNineCap.EightBulkTailCarryRecurrence

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkTailCarrySeparation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingResponseTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.trace_eq_of_responses))
macro "existingResponseFrame" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.pickedFrame))
macro "existingResponsePaired" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.paired_of_actual_traces))
macro "existingResponseEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.physical_edge))
macro "existingResponseLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.complete_length))
macro "existingResponseAligned" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.every_odd_aligned))
macro "existingResponseTargets" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkTailCarrySeparation
    `NeutralNineCap.EightBulkTailCarrySeparation.equal_targets))
macro "existingResponsePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

/-- Ordered responses on ten consecutive actual cap rows. -/
def responseWindow (k : Nat) (R : Nat → List Nat) (s : Nat) :
    Fin 10 → List (Nat × Nat) :=
  fun i => (periodicRow (304*k) R (s+i.val)).map carryResponse

/-- The same observable restricted to the actual omitted tail. -/
def tailResponseWindow (k : Nat) (R : Nat → List Nat) (s : Nat) :
    Fin 10 → List (Nat × Nat) :=
  fun i => ((periodicRow (304*k) R (s+i.val)).drop 4).map carryResponse

private def MatchedCarryWindow (k : Nat) (R : Nat → List Nat) (s d : Nat) : Prop :=
  ∀ i, i<10 →
    trace (completeRow k R (s+i)) (rightFrameAt (s+i)).lowIn =
      trace (completeRow k R (s+i+304*d)) (rightFrameAt (s+i)).lowIn ∧
    trace (completeRow k R (s+i)).reverse (rightFrameAt (s+i)).highIn =
      trace (completeRow k R (s+i+304*d)).reverse (rightFrameAt (s+i)).highIn

private theorem shifted_edge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t d : Nat) :
    Accept (rightFrameAt t) (completeRow k R (t+304*d))
      (completeRow k R (t+1+304*d)) := by
  have ha := existingResponseEdge k R hk h (t+304*d)
  have hc : (t+304*d)%304=t%304 := by omega
  have hf := existingEightCutFrameCongr (t+304*d) t hc
  have hn : t+304*d+1=t+1+304*d := by omega
  rw [hf,hn] at ha
  exact ha

private theorem equality_propagates (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) (hs : completeRow k R s=completeRow k R (s+304*d)) :
    ∀ n, completeRow k R (s+n)=completeRow k R (s+n+304*d) := by
  intro n
  induction n with
  | zero => simpa only [Nat.add_zero] using hs
  | succ n ih =>
    have ha := existingResponseEdge k R hk h (s+n)
    have hb := shifted_edge k R hk h (s+n) d
    rw [← ih] at hb
    simpa only [Nat.add_assoc] using existingResponseTargets _ _ _ _ ha hb

private theorem window_coalesces (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) (hm : MatchedCarryWindow k R s d) :
    completeRow k R (s+10)=completeRow k R (s+10+304*d) := by
  let A := fun i => completeRow k R (s+i)
  let B := fun i => completeRow k R (s+i+304*d)
  let F := fun i => existingResponseFrame (rightFrameAt (s+i)) (A i)
  have hp : ∀ i, i<10 → Paired (F i) (A i) (B i) (A (i+1)) (B (i+1)) := by
    intro i hi
    apply existingResponsePaired
    · simpa only [A,Nat.add_assoc] using existingResponseEdge k R hk h (s+i)
    · simpa only [B,Nat.add_assoc] using shifted_edge k R hk h (s+i) d
    · exact (existingResponseLength k R hk h (s+(i+1))).trans
        (existingResponseLength k R hk h (s+i)).symm
    · exact (existingResponseLength k R hk h (s+(i+1)+304*d)).trans
        (existingResponseLength k R hk h (s+i+304*d)).symm
    · exact (hm i hi).1
    · exact (hm i hi).2
  have hshape : ∀ j, j<5 →
      N152CarrySeparation.aligned (F (2*j)) ∨
      N152CarrySeparation.aligned (F (2*j+1)) := by
    intro j _
    by_cases ho : (s+2*j)%2=1
    · exact Or.inl (existingResponseAligned _ _ ho)
    · exact Or.inr (existingResponseAligned _ _ (by omega))
  have hlen : (A 10).length=(B 10).length := by
    exact (existingResponseLength k R hk h (s+10)).trans
      (existingResponseLength k R hk h (s+10+304*d)).symm
  exact ten_steps_coalesce F A B hp hshape hlen
    (existingResponseEdge k R hk h (s+10)).1
    (existingResponseEdge k R hk h (s+10+304*d)).1

private theorem matched_of_window (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) (hm : responseWindow k R s=responseWindow k R (s+304*d)) :
    MatchedCarryWindow k R s d := by
  intro i hi
  let t := s+i
  have hc := congrFun hm (show Fin 10 from ⟨i,hi⟩)
  change (periodicRow (304*k) R (s+i)).map carryResponse =
    (periodicRow (304*k) R (s+304*d+i)).map carryResponse at hc
  have ht : s+304*d+i=s+i+304*d := by omega
  rw [ht] at hc
  change (periodicRow (304*k) R t).map carryResponse =
    (periodicRow (304*k) R (t+304*d)).map carryResponse at hc
  have hclock : (t+304*d)%304=t%304 := by omega
  have hw := existingEightCutWordCongr (t+304*d) t hclock
  have hr : (completeRow k R t).map carryResponse =
      (completeRow k R (t+304*d)).map carryResponse := by
    simp only [completeRow,List.map_append,hw,hc]
  have hA : ∀ a ∈ completeRow k R t, a≤18 :=
    (existingResponseEdge k R hk h t).1
  have hl : (rightFrameAt t).lowIn≤1 := low_in_le t
  have hh : (rightFrameAt t).highIn≤1 :=
    (N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn
  refine ⟨existingResponseTrace _ _ _ hl hA hr,?_⟩
  apply existingResponseTrace _ _ _ hh
  · intro a ha
    exact hA a (List.mem_reverse.mp ha)
  · simpa only [List.map_reverse] using congrArg List.reverse hr

private theorem complete_period (k : Nat) (R : Nat → List Nat) (t : Nat) :
    completeRow k R (t+304*k)=completeRow k R t := by
  have hc : (t+304*k)%304=t%304 := by omega
  have hw := existingEightCutWordCongr (t+304*k) t hc
  simp only [completeRow,periodicRow,hw,Nat.add_mod,Nat.mod_self,
    Nat.add_zero,Nat.mod_mod]

/-- On one genuine closed physical orbit, a ten-edge response window
encodes the entire phase-aligned cap row. The forward implication uses
the original full period to carry coalescence back to the selected row.
The reverse implication uses deterministic complete Accept successors. -/
theorem response_window_eq_iff_cap_row_eq (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) :
    responseWindow k R s=responseWindow k R (s+304*d) ↔
      periodicRow (304*k) R s=periodicRow (304*k) R (s+304*d) := by
  have hword : word (s+304*d)=word s :=
    existingEightCutWordCongr (s+304*d) s (by omega)
  constructor
  · intro hm
    have he := window_coalesces k R hk h s d (matched_of_window k R hk h s d hm)
    have hp := equality_propagates k R hk h (s+10) d he (304*k-10)
    have ht : s+10+(304*k-10)=s+304*k := by omega
    rw [ht] at hp
    have ht' : s+304*k+304*d=s+304*d+304*k := by omega
    rw [ht',complete_period k R s,complete_period k R (s+304*d)] at hp
    change word s++periodicRow (304*k) R s =
      word (s+304*d)++periodicRow (304*k) R (s+304*d) at hp
    rw [hword] at hp
    exact (List.append_inj hp rfl).2
  · intro hr
    have he : completeRow k R s=completeRow k R (s+304*d) := by
      simp only [completeRow,hword,hr]
    funext i
    have hp := equality_propagates k R hk h s d he i.val
    have hw := existingEightCutWordCongr (s+i.val+304*d) (s+i.val) (by omega)
    change word (s+i.val)++periodicRow (304*k) R (s+i.val) =
      word (s+i.val+304*d)++periodicRow (304*k) R (s+i.val+304*d) at hp
    rw [hw] at hp
    have hc := (List.append_inj hp rfl).2
    change (periodicRow (304*k) R (s+i.val)).map carryResponse =
      (periodicRow (304*k) R (s+304*d+i.val)).map carryResponse
    have ht : s+304*d+i.val=s+i.val+304*d := by omega
    rw [ht]
    exact congrArg (List.map carryResponse) hc

private theorem return_of_equal (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) (_hd : 0<d) (hs : completeRow k R s=completeRow k R (s+304*d)) :
    ∃ S : Nat → List Nat, EightBulkMass.ReturningRightCaps (304*d) S := by
  let q := 304*s
  have hsq : s≤q := by dsimp [q]; omega
  have hq : s+(q-s)=q := by omega
  have he := equality_propagates k R hk h s d hs (q-s)
  have hroot : completeRow k R q=completeRow k R (q+304*d) := by
    simpa only [hq] using he
  change word q++periodicRow (304*k) R q =
    word (q+304*d)++periodicRow (304*k) R (q+304*d) at hroot
  have hcap : periodicRow (304*k) R q=periodicRow (304*k) R (q+304*d) :=
    (List.append_inj hroot
      ((existingResponsePorts q).1.trans (existingResponsePorts (q+304*d)).1.symm)).2
  let S : Nat → List Nat := fun t => periodicRow (304*k) R (q+t)
  have hclose : S (304*d)=S 0 := by
    simpa only [S,Nat.add_zero] using hcap.symm
  refine ⟨S,?_⟩
  intro t ht
  have ha := existingResponseEdge k R hk h (q+t)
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
    (word (EightBulkRotation.next t)++S ((t+1)%(304*d)))
  rw [existingEightCutWordNext t]
  have hn : S ((t+1)%(304*d))=S (t+1) := by
    by_cases hlast : t+1=304*d
    · rw [hlast,Nat.mod_self]
      exact hclose.symm
    · rw [Nat.mod_eq_of_lt (by omega : t+1<304*d)]
  rw [hn]
  exact ha'

/-- A repeated response window gives a genuine304*d closing return.
The accepted Period theorem supplies the divisibility conclusion; its
mass forecast and nine-state argument are not reproved here. -/
theorem response_window_laps_divisible9 (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s d : Nat) (hm : responseWindow k R s=responseWindow k R (s+304*d)) :
    9∣d := by
  by_cases hd : d=0
  · subst d
    exact Nat.dvd_zero 9
  · have hd' : 0<d := by omega
    have he := window_coalesces k R hk h s d (matched_of_window k R hk h s d hm)
    obtain ⟨S,hS⟩ := return_of_equal k R hk h (s+10) d hd' he
    exact NeutralNineCap.EightBulkPeriod.returning_right_caps_laps_divisible9 d S hS

private theorem ordered_windows_equal (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s a b : Nat) (hab : a≤b) (hb : b<9)
    (hw : responseWindow k R (s+304*a)=responseWindow k R (s+304*b)) :
    a=b := by
  have ht : s+304*a+304*(b-a)=s+304*b := by omega
  have hm : responseWindow k R (s+304*a)=
      responseWindow k R (s+304*a+304*(b-a)) := by
    rw [ht]
    exact hw
  have hd := response_window_laps_divisible9 k R hk h (s+304*a) (b-a) hm
  obtain ⟨q,hq⟩ := hd
  omega

/-- Nine consecutive lap-aligned response windows are pairwise distinct.
A positive bounded tail width alone does not contradict this requirement. -/
theorem nine_lap_response_windows_injective (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (s : Nat) :
    ∀ a b : Fin 9,
      responseWindow k R (s+304*a.val)=responseWindow k R (s+304*b.val) → a=b := by
  intro a b hab
  apply Fin.ext
  by_cases hle : a.val≤b.val
  · exact ordered_windows_equal k R hk h s a.val b.val hle b.isLt hab
  · exact (ordered_windows_equal k R hk h s b.val a.val
      (by omega) a.isLt hab.symm).symm

/-- With the SAME all-time reference-prefix premise, these nine distinct
windows belong to the actual omitted tails. No new inlet, exterior,
HeadRigid7 premise, or cap existence is supplied. -/
theorem nine_lap_tail_windows_injective (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hp : ∀ t, (periodicRow (304*k) R t).take 4=(word t).take 4)
    (s : Nat) :
    ∀ a b : Fin 9,
      tailResponseWindow k R (s+304*a.val)=tailResponseWindow k R (s+304*b.val) → a=b := by
  intro a b hab
  apply nine_lap_response_windows_injective k R hk h s
  funext i
  let A := periodicRow (304*k) R (s+304*a.val+i.val)
  let B := periodicRow (304*k) R (s+304*b.val+i.val)
  have ht := congrFun hab i
  change (A.drop 4).map carryResponse=(B.drop 4).map carryResponse at ht
  have hclock : (s+304*b.val+i.val)%304=(s+304*a.val+i.val)%304 := by omega
  have hw := existingEightCutWordCongr
    (s+304*b.val+i.val) (s+304*a.val+i.val) hclock
  have hprefix : A.take 4=B.take 4 := by
    calc
      A.take 4=(word (s+304*a.val+i.val)).take 4 := hp _
      _=(word (s+304*b.val+i.val)).take 4 := congrArg (List.take 4) hw.symm
      _=B.take 4 := (hp _).symm
  change A.map carryResponse=B.map carryResponse
  calc
    A.map carryResponse=(A.take 4++A.drop 4).map carryResponse :=
      congrArg (List.map carryResponse) (List.take_append_drop 4 A).symm
    _=(B.take 4++B.drop 4).map carryResponse := by
      simp only [List.map_append,hprefix,ht]
    _=B.map carryResponse :=
      congrArg (List.map carryResponse) (List.take_append_drop 4 B)

#print axioms response_window_eq_iff_cap_row_eq
#print axioms response_window_laps_divisible9
#print axioms nine_lap_response_windows_injective
#print axioms nine_lap_tail_windows_injective

end NeutralNineCap.EightBulkTailCarryRecurrence
