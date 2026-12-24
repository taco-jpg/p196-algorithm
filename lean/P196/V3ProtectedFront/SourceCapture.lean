import P196.V3ProtectedFront.Window
import P196.V3ProtectedFront.PrefixLift
import P196.V3PostRefillContinuation.FiveEdges

/-! Exact source capture after one normalization of two original V3
sources. The raw phase-four word is not identified with its own digits
or pairword. Its actual pairword is the phase-five captured frame. -/
namespace V3ProtectedFront.SourceCapture
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.PrefixLift
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def phase4 : Fin 8 := ⟨4,by decide⟩
def phase5 : Fin 8 := ⟨5,by decide⟩
def seed (c : Fin 2) : List Nat := (tile phase4).take 19++[0,17+c.val]
def daughter (c : Fin 2) : List Nat := (tile phase5).take 19++[9,8+c.val]
def fixedPrefix (c : Fin 2) : List Nat := cap phase4++tile phase4++seed c
def fixedDaughter (c : Fin 2) : List Nat := cap phase5++tile phase5++daughter c
def protectedPrefix (a : Nat) (c : Fin 2) : List Nat :=
  cap phase5++rp (tile phase5) (a+1)++daughter c

private theorem seed_bound (c : Fin 2) : ∀ z ∈ seed c,z≤18 := by
  have h : ∀ c : Fin 2,(seed c).all (fun z => decide (z≤18))=true := by
    decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp (h c) z hz)

theorem checked_source_step (c : Fin 2) :
    PrefixStep (fixedPrefix c) (fixedDaughter c) := by
  have h : ∀ c : Fin 2,PrefixStep (fixedPrefix c) (fixedDaughter c) := by
    unfold PrefixStep
    decide +kernel
  exact h c

/-- A finite two-inlet calculation is lifted to every positive exterior
width using the existing exact arbitrary-centre pairword theorem. -/
theorem captured_pairword (a : Nat) (c : Fin 2) (E : List Nat)
    (hE : ∀ z ∈ E,z≤18) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (val 10 (template phase4 (a+1) (frame (seed c) E)))=
        frame (protectedPrefix a c) D := by
  exact lift_one_tile_prefix phase4 a (seed c) (daughter c) E
    (seed_bound c) hE (checked_source_step c)

theorem protectedPrefix_length (a : Nat) (c : Fin 2) :
    (protectedPrefix a c).length=39+20*(a+1)+21 := by
  have hu := (phase_bounds phase5).2.1
  have hb := (phase_bounds phase5).1
  simp only [protectedPrefix,daughter,List.length_append,length_rp,
    List.length_take,hb,hu,List.length_cons,List.length_nil]
  omega

theorem protectedPrefix_split (a : Nat) (c : Fin 2) :
    protectedPrefix a c=
      outerPrefix phase5 (a+1) ⟨17,by decide⟩++
        [(tile phase5).getD 17 0,(tile phase5).getD 18 0,9,8+c.val] := by
  have hf : ∀ c : Fin 2,daughter c=
      (tile phase5).take 17++
        [(tile phase5).getD 17 0,(tile phase5).getD 18 0,9,8+c.val] := by
    decide +kernel
  simp only [protectedPrefix,outerPrefix,hf,List.append_assoc]

/-- The concrete moving-wall source is rewritten as an actual symmetric
coefficient frame before applying canonical normalization. -/
theorem moving_source_capture (a k : Nat) (c : Fin 2) (J V C : List Nat)
    (hJ : ∀ z ∈ J,z≤18) (hV : ∀ z ∈ V,z≤18) (hC : ∀ z ∈ C,z≤18)
    (hs : (seed c).IsPrefix J) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (val 10 (MovingWall.mwtm (cap phase4) (tile phase4)
        J V C (a+1) k))=frame (protectedPrefix a c) D := by
  let M := rp V k++C++rp V.reverse k
  have hm : ∀ z ∈ M,z≤18 := by
    intro z hz
    simp only [M,List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact MultiCounterJunction.rp_bound (b:=10) hV k z hz
    · exact hC z hz
    · exact MultiCounterJunction.rp_bound (b:=10)
        (fun z hz => hV z (List.mem_reverse.mp hz)) k z hz
  obtain ⟨E,he⟩ := frame_shrink J (seed c) M hs
  have hE : ∀ z ∈ E,z≤18 := frame_inner_bound (seed c) E
    (by rw [←he]; exact frame_bound J M hJ hm)
  have hw : MovingWall.mwtm (cap phase4) (tile phase4) J V C (a+1) k=
      template phase4 (a+1) (frame J M) := by
    simp only [MovingWall.mwtm,template,frame,M,List.append_assoc]
  rw [hw,he]
  exact captured_pairword a c E hE

open MovingWall V3JunctionClosure V3JunctionTail V3NeutralChannel
open V3SourceConnection.Regroup V3ComplementBuffer.Transport
open V3ComplementBuffer.Buffer V3PostRefillContinuation
open V3MovingRecharge.Ordinary

def original (c : Fin 2) : List Nat :=
  if c.val=0 then U 0++[16,4,7] else U 0++[7]

def originalJunction (q : Nat) (c : Fin 2) : List Nat :=
  FiveEdges.junction 0 4 q (original c) 0

def originalValue (q outer k : Nat) (c : Fin 2) : Nat :=
  val 10 (mwtm (B 4) (U 4) (originalJunction q c) (V 4) (C 4) outer k)

private theorem original_checks (c : Fin 2) :
    (∀ z ∈ original c,z≤18) ∧ (U 0).IsPrefix (original c) ∧
      (seed c).IsPrefix (ReachedPair.postPrefix 0 (original c)) := by
  have h : ∀ c : Fin 2,
      (∀ z ∈ original c,z≤18) ∧ (U 0).IsPrefix (original c) ∧
        (seed c).IsPrefix (ReachedPair.postPrefix 0 (original c)) := by
    decide +kernel
  exact h c

theorem original_junction_seed (q : Nat) (c : Fin 2) :
    (seed c).IsPrefix (originalJunction q c) := by
  apply (original_checks c).2.2.trans
  refine ⟨buffer 4++dual (V3RefillCompatibility.PostRefill.second 4)++
    (List.replicate (q+2+1) 9++V3RefillCompatibility.PostRefill.second 4),?_⟩
  simp only [originalJunction,FiveEdges.junction,OriginalPair.start,correlated,
    word,List.append_assoc,Nat.zero_add]

/-- These are precisely the two original finite source suffixes, with
arbitrary neutral and inner reserves. The ordinary integer is evaluated
from the phase-four template; its actual pairword has phase five. -/
theorem original_value_capture (q a k : Nat) (c : Fin 2) :
    ∃ D,(∀ z ∈ D,z≤18) ∧
      sourceWord (originalValue q (a+1) k c)=
        frame (protectedPrefix a c) D := by
  have checks := original_checks c
  have he := FiveEdges.five_original_edges 0 4 q (original c)
    (by decide) (by decide) checks.1 checks.2.1 ⟨0,by decide⟩
  have hh := (mwedgeOK_sound he).1
  change MWHyp 10 (B 4) (U 4) (originalJunction q c) (V 4) (C 4) at hh
  have h := moving_source_capture a k c (originalJunction q c) (V 4) (C 4)
    hh.boundJ hh.boundV hh.boundC (original_junction_seed q c)
  exact h

theorem original_value_positive (q outer k : Nat) (c : Fin 2) :
    0<originalValue q outer k c := by
  have hp := cap_value_positive phase4
  change 0<val 10 (B 4) at hp
  simp only [originalValue,mwtm]
  rw [val_append]
  omega

#print axioms checked_source_step
#print axioms captured_pairword
#print axioms protectedPrefix_length
#print axioms protectedPrefix_split
#print axioms moving_source_capture
#print axioms original_junction_seed
#print axioms original_value_capture
#print axioms original_value_positive
end V3ProtectedFront.SourceCapture
