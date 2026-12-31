import CompactSpatialIncomingGroups
import Lean.PrivateName

/-! Exact recovery of the middle even-low word at a prescribed two-layer seam.
The full outer profile p, inner target q, and inner odd word O are fixed.
The two SAME Links determine every relevant middle-low bit. This is not
one-layer canonicalization: the actual middle profile and both actual
columns are retained. No donor connection or satisfying odd word is supplied. -/
namespace Rec0Rotation.CompactSpatialTwoLayerMeeting
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactSpatialIncomingGroups
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

macro "meetingOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.phase_step))
macro "meetingOriginalResidue" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.residue_recover))
macro "meetingOriginalConstruct" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.link_of_compatible))
macro "meetingOriginalTick" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.tick_four))

def deletingValue (p : Profile) (i : Time) : Nat :=
  residueValue (p i).hi (p i).lo (p i).delay

def middleHigh (q : Profile) (O : Time → Fin 2) (i : Time) : Nat :=
  (predecessorColumn q O i+(q i).hi)/10

/-- Used at phase3; the following deleting coefficient is fixed by p. -/
def beforeDeleting (p q : Profile) (O : Time → Fin 2) (i : Time) : Nat :=
  (deletingValue p (tick i)+10*predecessorLow q O (fun _ => 0) i+
    10*(p i).hi-(p i).lo-middleHigh q O i)/2

/-- The subtraction is exact on an actual two-Link seam. -/
def growingNumerator (p q : Profile) (O : Time → Fin 2) (i : Time) : Nat :=
  predecessorColumn q O (tick i)+10*(q i).lo+10*(p i).hi+
    (p i).lo+(p i).delay-
    (predecessorColumn q O i+beforeDeleting p q O (tick i)+middleHigh q O i)

def recoveredLowValue (p q : Profile) (O : Time → Fin 2) (i : Time) : Nat :=
  if i.val%4=0 then (deletingValue p i+(p i).lo)/10
  else if i.val%4=2 then growingNumerator p q O i/11
  else 0

/-- Total bit selection. Actual-seam necessity proves that the selected
natural value is already the exact original bit, rather than a truncation. -/
def recoveredLow (p q : Profile) (O : Time → Fin 2) (i : Time) : Fin 2 :=
  if recoveredLowValue p q O i=0 then 0 else 1

private theorem middle_high (q : Profile) (O M : Time → Fin 2) (i : Time) :
    (predecessorProfile q O M i).hi=middleHigh q O i := rfl

private theorem middle_low_even (q : Profile) (O M : Time → Fin 2)
    (i : Time) (hi : i.val%2=0) :
    (predecessorProfile q O M i).lo=(M i).val := by
  simp only [predecessorProfile,predecessorLow,hi,ite_true]

private theorem middle_low_odd (q : Profile) (O M : Time → Fin 2)
    (i : Time) (hi : i.val%2≠0) :
    (predecessorProfile q O M i).lo=
      predecessorLow q O (fun _ => 0) i := by
  simp only [predecessorProfile,predecessorLow,hi,ite_false]

private theorem actual_deleting (p r : Profile) (x : Column)
    (hr : ∀ i, (r i).hi≤1) (h : Link p x r)
    (i : Time) (hi : i.val%4=0) :
    x i=deletingValue p i := by
  have hs : Step 0 (p i) (x i) (x (tick i)) (r i) := by
    simpa only [hi] using meetingOriginalPhase h i
  have hd : (x i+(p i).lo)%10=(p i).delay := by
    simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance] using
      hs.2.2.2.2.2.1
  exact meetingOriginalResidue (x i) (r i).hi (p i).hi (p i).lo (p i).delay
    hs.2.1 (hr i) hs.1.1 hs.2.2.2.2.1 hd

private theorem actual_before_deleting (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M))
    (i : Time) (hi : i.val%4=3) :
    x i=beforeDeleting p q O i := by
  have hin := meetingOriginalConstruct q O M hq hM
  have hr : ∀ j, (predecessorProfile q O M j).hi≤1 :=
    fun j => (hin j).1.2.1
  have ht : (tick i).val%4=0 := by
    have hh:=meetingOriginalTick i
    omega
  have hd:=actual_deleting p (predecessorProfile q O M) x hr hout (tick i) ht
  have hs : Step 3 (p i) (x i) (x (tick i))
      (predecessorProfile q O M i) := by
    simpa only [hi] using meetingOriginalPhase hout i
  have he : (x i+(p i).lo)%10+
      (x i+(predecessorProfile q O M i).hi)%10=x (tick i) := by
    simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance] using
      hs.2.2.2.2.2.1
  have hl:=hs.2.2.2.1
  have hh:=hs.2.2.2.2.1
  have hlow:=middle_low_odd q O M i (by omega)
  have hhigh:=middle_high q O M i
  unfold beforeDeleting
  rw [← hd,← hlow,← hhigh]
  omega

/-- The original two growing Steps give an exact coefficient11 middle-carry
equation. Every quantity belongs to the SAME outer and inner columns. -/
theorem growing_two_layer_balance (p r q : Profile) (x y : Column)
    (hout : Link p x r) (hin : Link r y q)
    (i : Time) (hi : i.val%4=2) :
    11*(r i).lo+y i+x (tick i)+(r i).hi=
      y (tick i)+10*(q i).lo+10*(p i).hi+(p i).lo+(p i).delay := by
  have ho : Step 2 (p i) (x i) (x (tick i)) (r i) := by
    simpa only [hi] using meetingOriginalPhase hout i
  have hn : Step 2 (r i) (y i) (y (tick i)) (q i) := by
    simpa only [hi] using meetingOriginalPhase hin i
  have hoL:=ho.2.2.2.1
  have hoH:=ho.2.2.2.2.1
  have hnL:=hn.2.2.2.1
  have hoE : (x i+(p i).lo)%10+(p i).delay=x (tick i) := by
    simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance] using
      ho.2.2.2.2.2.1
  have hoB : (r i).delay=(x i+(r i).hi)%10 := by
    simpa [W20Spatial.Bind,W20ScalarT240.clock,W20ScalarT240.advance] using
      ho.2.2.2.2.2.2
  have hnE : (y i+(r i).lo)%10+(r i).delay=y (tick i) := by
    simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance] using
      hn.2.2.2.2.2.1
  omega

private theorem actual_even_value (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M))
    (i : Time) (hi : i.val%2=0) :
    recoveredLowValue p q O i=(M i).val := by
  have hin := meetingOriginalConstruct q O M hq hM
  have hr : ∀ j, (predecessorProfile q O M j).hi≤1 :=
    fun j => (hin j).1.2.1
  have hl:=middle_low_even q O M i hi
  by_cases h0 : i.val%4=0
  · have hd:=actual_deleting p (predecessorProfile q O M) x hr hout i h0
    have hc : (x i+(p i).lo)/10=(predecessorProfile q O M i).lo :=
      (hout i).2.2.2.1
    rw [hd,hl] at hc
    simpa only [recoveredLowValue,h0,ite_true] using hc
  · have h2 : i.val%4=2 := by omega
    have ht : (tick i).val%4=3 := by
      have hh:=meetingOriginalTick i
      omega
    have hx:=actual_before_deleting p q O M x hq hM hout (tick i) ht
    have hb:=growing_two_layer_balance p (predecessorProfile q O M) q
      x (predecessorColumn q O) hout hin i h2
    have hh:=middle_high q O M i
    rw [hl,hh,hx] at hb
    have hnum : growingNumerator p q O i=11*(M i).val := by
      dsimp only [growingNumerator]
      omega
    rw [recoveredLowValue,if_neg h0,if_pos h2,hnum]
    omega

private theorem actual_even_bit (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M))
    (i : Time) (hi : i.val%2=0) :
    (recoveredLow p q O i).val=(M i).val := by
  have hv:=actual_even_value p q O M x hq hM hout i hi
  have hm:=(M i).isLt
  have hc : (M i).val=0 ∨ (M i).val=1 := by omega
  rcases hc with h0 | h1
  · simp [recoveredLow,hv,h0]
  · simp [recoveredLow,hv,h1]

private theorem actual_low_agreement (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M)) (i : Time) :
    predecessorLow q O M i=predecessorLow q O (recoveredLow p q O) i := by
  by_cases hi : i.val%2=0
  · simpa only [predecessorLow,hi,ite_true] using
      (actual_even_bit p q O M x hq hM hout i hi).symm
  · simp only [predecessorLow,hi,ite_false]

/-- Recovery retains the actual middle profile and both actual columns.
In particular no deeper-chain preservation is inferred from canonical lows. -/
theorem recover_same_middle (p q : Profile) (O M : Time → Fin 2)
    (x : Column) (hq : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (hout : Link p x (predecessorProfile q O M)) :
    (∀ i : Time, i.val%2=0 →
      recoveredLowValue p q O i=(M i).val ∧
      (recoveredLow p q O i).val=(M i).val) ∧
    predecessorProfile q O M=predecessorProfile q O (recoveredLow p q O) ∧
    CarryCompatible q O (recoveredLow p q O) ∧
    Link p x (predecessorProfile q O (recoveredLow p q O)) ∧
    Link (predecessorProfile q O (recoveredLow p q O)) (predecessorColumn q O) q := by
  have hl:=actual_low_agreement p q O M x hq hM hout
  have hp : predecessorProfile q O M=
      predecessorProfile q O (recoveredLow p q O) := by
    funext i
    simp only [predecessorProfile,hl i]
  have hc : CarryCompatible q O (recoveredLow p q O) := by
    unfold CarryCompatible at hM ⊢
    intro i
    simpa only [hl i] using hM i
  refine ⟨?_,hp,hc,?_,meetingOriginalConstruct q O (recoveredLow p q O) hq hc⟩
  · intro i hi
    exact ⟨actual_even_value p q O M x hq hM hout i hi,
      actual_even_bit p q O M x hq hM hout i hi⟩
  · simpa only [hp] using hout

/-- A complete two-layer prescribed meeting test. The middle120 even bits
are recovered rather than searched; the remaining group tests are the
accepted four-choice tests of the SAME full prescribed outer profile. -/
theorem two_layer_meeting_iff (p q : Profile) (O : Time → Fin 2)
    (hp : ∀ i, (p i).lo≤1) (hq : ∀ i, (q i).hi≤1) :
    (∃ M : Time → Fin 2, ∃ x : Column,
      CarryCompatible q O M ∧ Link p x (predecessorProfile q O M)) ↔
    CarryCompatible q O (recoveredLow p q O) ∧
      ∀ b : CompactSpatialIncomingGroups.Group,
        ∃ e : CompactSpatialIncomingGroups.OddChoice,
        GroupMatches p (predecessorProfile q O (recoveredLow p q O)) b
          (prescribedChoice p hp b e) := by
  constructor
  · rintro ⟨M,x,hM,hx⟩
    obtain ⟨_,_,hc,ho,hin⟩:=recover_same_middle p q O M x hq hM hx
    have hh : ∀ i, (predecessorProfile q O (recoveredLow p q O) i).hi≤1 :=
      fun i => (hin i).1.2.1
    exact ⟨hc,(prescribed_source_iff_four p
      (predecessorProfile q O (recoveredLow p q O)) hp hh).mp ⟨x,ho⟩⟩
  · rintro ⟨hc,hg⟩
    have hin:=meetingOriginalConstruct q O (recoveredLow p q O) hq hc
    have hh : ∀ i, (predecessorProfile q O (recoveredLow p q O) i).hi≤1 :=
      fun i => (hin i).1.2.1
    obtain ⟨x,hx⟩:=(prescribed_source_iff_four p
      (predecessorProfile q O (recoveredLow p q O)) hp hh).mpr hg
    exact ⟨recoveredLow p q O,x,hc,hx⟩

/-- The unchanged original donor is the actual outer endpoint at all240
times. This reduces its two-layer meeting equation without selecting O. -/
theorem donor_two_layer_meeting_iff (u : Nat) (q : Profile) (O : Time → Fin 2)
    (hp : ∀ i : Time, (donorPort u i.val).lo≤1)
    (hq : ∀ i, (q i).hi≤1) :
    (∃ M : Time → Fin 2, ∃ x : Column,
      CarryCompatible q O M ∧
      Link (fun i => donorPort u i.val) x (predecessorProfile q O M)) ↔
    CarryCompatible q O (recoveredLow (fun i => donorPort u i.val) q O) ∧
      ∀ b : CompactSpatialIncomingGroups.Group,
        ∃ e : CompactSpatialIncomingGroups.OddChoice,
        GroupMatches (fun i => donorPort u i.val)
          (predecessorProfile q O (recoveredLow (fun i => donorPort u i.val) q O)) b
          (prescribedChoice (fun i => donorPort u i.val) hp b e) :=
  two_layer_meeting_iff (fun i => donorPort u i.val) q O hp hq

#print axioms growing_two_layer_balance
#print axioms recover_same_middle
#print axioms two_layer_meeting_iff
#print axioms donor_two_layer_meeting_iff
end Rec0Rotation.CompactSpatialTwoLayerMeeting
