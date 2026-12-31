import CompactSpatialTwelveRing
import Lean.PrivateName

/-! Exact incoming Links for the accepted twelve-phase cut0 profile.
Original Time240 and tick are retained. The incoming column is fixed;
six even-phase carry choices remain. No exterior cap is asserted. -/
namespace Rec0Rotation.CompactSpatialTwelveIncoming
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactSpatialTwelveRing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "incomingRingStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

def phase (i : Time) : Phase12 := ⟨i.val%12,by omega⟩
def HeadFields (t : Phase12) (a x y : Nat) : Prop :=
  (x+a)/10=(ringPort t 0).lo ∧
    if t.val%4=0 then (x+(ringPort t 0).hi)%10+(ringPort t 0).delay=y
    else if t.val%2=1 then (x+a)%10+(x+(ringPort t 0).hi)%10=y
    else (x+(ringPort t 0).hi)%10=(ringPort t 0).delay

private theorem fields_of_step (t : Phase12) (p : Port) (x y : Nat)
    (h : Step t.val p x y (ringPort t 0)) : HeadFields t p.lo x y := by
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨
      t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 ∨
      t.val=10 ∨ t.val=11 := by
    have := t.isLt
    omega
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
  all_goals
    simp [HeadFields,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ht] at h ⊢
    omega

private theorem finite_stationary :
    ∀ t : Phase12, ∀ a : Fin 2, ∀ x : Fin 19,
      t.val%4=2 →
      (x.val+a.val)/10=(ringPort t 0).lo →
      (x.val+(ringPort t 0).hi)%10=(ringPort t 0).delay →
      x.val=ringRow t 3 := by
  decide +kernel

private theorem finite_backward :
    ∀ t : Phase12, ∀ a : Fin 2, ∀ x : Fin 19,
      HeadFields t a.val x.val (ringRow (nextPhase t) 3) →
      x.val=ringRow t 3 := by
  unfold HeadFields
  decide +kernel

private theorem stationary_forced (t : Phase12) (p : Port) (x y : Nat)
    (ht : t.val%4=2) (h : Step t.val p x y (ringPort t 0)) :
    x=ringRow t 3 := by
  have ha := h.1.1
  have hx := h.2.1
  have ht2 : t.val%2=0 := by omega
  have hf := fields_of_step t p x y h
  have hh : (x+p.lo)/10=(ringPort t 0).lo ∧
      (x+(ringPort t 0).hi)%10=(ringPort t 0).delay := by
    simpa [HeadFields,ht,ht2] using hf
  exact finite_stationary t ⟨p.lo,by omega⟩ ⟨x,by omega⟩ ht hh.1 hh.2

private theorem backward_forced (t : Phase12) (p : Port) (x : Nat)
    (h : Step t.val p x (ringRow (nextPhase t) 3) (ringPort t 0)) :
    x=ringRow t 3 := by
  have ha := h.1.1
  have hx := h.2.1
  exact finite_backward t ⟨p.lo,by omega⟩ ⟨x,by omega⟩
    (fields_of_step t p x (ringRow (nextPhase t) 3) h)

private theorem phased_step (p : Profile) (x : Column)
    (h : Link p x (ringProfile 0)) (i : Time) :
    Step (phase i).val (p i) (x i) (x (tick i)) (ringPort (phase i) 0) := by
  have hs := h i
  change Step i.val (p i) (x i) (x (tick i)) (ringPort (phase i) 0) at hs
  have hm : (i.val%12)%4=i.val%4 := by omega
  apply (incomingRingStepPhase (phase i).val (p i)
    (ringPort (phase i) 0) (x i) (x (tick i))).mpr
  simpa only [phase,hm] using
    (incomingRingStepPhase i.val (p i)
      (ringPort (phase i) 0) (x i) (x (tick i))).mp hs

private theorem successor_row (i : Time) :
    ringColumn 3 (tick i)=ringRow (nextPhase (phase i)) 3 := by
  have hm : ((i.val+1)%240)%12=(i.val%12+1)%12 := by omega
  simp only [ringColumn,tick,nextPhase,phase,hm]

/-- Every original incoming Link has the same complete column3 trace. -/
theorem incoming_column (p : Profile) (x : Column)
    (h : Link p x (ringProfile 0)) : x=ringColumn 3 := by
  have anchor : ∀ i : Time, i.val%4=2 → x i=ringColumn 3 i := by
    intro i hi
    change x i=ringRow (phase i) 3
    exact stationary_forced (phase i) (p i) (x i) (x (tick i))
      (by dsimp only [phase]; omega) (phased_step p x h i)
  have back : ∀ i : Time, x (tick i)=ringColumn 3 (tick i) →
      x i=ringColumn 3 i := by
    intro i hi
    have hs := phased_step p x h i
    rw [hi,successor_row i] at hs
    exact backward_forced (phase i) (p i) (x i) hs
  funext i
  have hi : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hi with h0|h1|h2|h3
  · apply back i
    apply back (tick i)
    apply anchor
    dsimp only [tick]
    omega
  · apply back i
    apply anchor
    dsimp only [tick]
    omega
  · exact anchor i h2
  · apply back i
    apply back (tick i)
    apply back (tick (tick i))
    apply anchor
    dsimp only [tick]
    omega

def incomingPort (t : Phase12) (e : Fin 2) : Port :=
  match t.val with
  | 0 => ⟨e.val,1,2+e.val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨e.val,1,4-e.val⟩
  | 3 => ⟨0,0,0⟩
  | 4 => ⟨e.val,1,7+e.val⟩
  | 5 => ⟨1,1,0⟩
  | 6 => ⟨e.val,0,5-e.val⟩
  | 7 => ⟨1,1,0⟩
  | 8 => ⟨e.val,0,8+e.val⟩
  | 9 => ⟨1,1,0⟩
  | 10 => ⟨e.val,0,5-e.val⟩
  | _ => ⟨0,0,0⟩
def incomingProfile (e : Time → Fin 2) : Profile :=
  fun i => incomingPort (phase i) (e i)

private theorem finite_incoming :
    ∀ t : Phase12, ∀ e : Fin 2,
      Step t.val (incomingPort t e) (ringRow t 3)
        (ringRow (nextPhase t) 3) (ringPort t 0) := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem finite_port :
    ∀ t : Phase12, ∀ a b : Fin 2, ∀ d : Fin 10,
      Step t.val ⟨a.val,b.val,d.val⟩ (ringRow t 3)
        (ringRow (nextPhase t) 3) (ringPort t 0) →
      (⟨a.val,b.val,d.val⟩ : Port)=incomingPort t a := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

/-- The even-phase carry choices are genuine original incoming Links. -/
theorem incoming_links (e : Time → Fin 2) :
    Link (incomingProfile e) (ringColumn 3) (ringProfile 0) := by
  intro i
  have hs := finite_incoming (phase i) (e i)
  have hm : (i.val%12)%4=i.val%4 := by omega
  have hn : ((i.val+1)%240)%12=(i.val%12+1)%12 := by omega
  apply (incomingRingStepPhase i.val _ _ _ _).mpr
  have hh := (incomingRingStepPhase (phase i).val _ _ _ _).mp hs
  simpa only [incomingProfile,ringColumn,ringProfile,phase,tick,nextPhase,hm,hn] using hh

/-- Complete characterization, with no predecessor-profile assumption. -/
theorem incoming_iff (p : Profile) (x : Column) :
    Link p x (ringProfile 0) ↔
      x=ringColumn 3 ∧ ∃ e : Time → Fin 2, p=incomingProfile e := by
  constructor
  · intro h
    have hx := incoming_column p x h
    refine ⟨hx,?_⟩
    let e : Time → Fin 2 := fun i =>
      ⟨(p i).lo,by have hb := (h i).1.1; omega⟩
    refine ⟨e,?_⟩
    funext i
    have hv := (h i).1
    have hlo := hv.1
    have hhi := hv.2.1
    have hd := hv.2.2.1
    have hs := phased_step p x h i
    rw [hx,successor_row i] at hs
    exact finite_port (phase i) (e i) ⟨(p i).hi,by omega⟩
      ⟨(p i).delay,by omega⟩ hs
  · rintro ⟨rfl,e,rfl⟩
    exact incoming_links e

#print axioms incoming_column
#print axioms incoming_links
#print axioms incoming_iff
end Rec0Rotation.CompactSpatialTwelveIncoming
