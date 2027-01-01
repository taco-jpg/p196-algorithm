import CompactDonorEscapeSecondBarrier
import CompactFiniteColumnCycle
import CompactDonorBOneActualWindow
import CompactRootPredecessor
import Lean.PrivateName

/-! A phase2/3 growing-zero pair persists through every SAME Link with
a valid actual target. The remaining Joined tail supplies that validity.
Every terminal-family growing phase has strictly positive delay. -/
namespace Rec0Rotation.CompactGrowingZeroPair
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "growingZeroGrow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.grow_linear))
macro "growingZeroOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorEscapeSecondBarrier
    `Rec0Rotation.CompactDonorEscapeSecondBarrier.odd_linear))
macro "growingZeroPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "growingZeroPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

def GrowingZeroPair (p : Profile) (i : Time) : Prop :=
  p i=(⟨0,1,0⟩ : Port) ∧ p (tick i)=(⟨1,1,0⟩ : Port)

private theorem local_pair
    (q0 q1 : Port) (x0 x1 x2 : Nat)
    (f0 : Step 2 (⟨0,1,0⟩ : Port) x0 x1 q0)
    (f1 : Step 3 (⟨1,1,0⟩ : Port) x1 x2 q1)
    (b0 : q0.hi≤1) (b1 : q1.hi≤1) :
    q0=(⟨0,1,0⟩ : Port) ∧ q1=(⟨1,1,0⟩ : Port) ∧
    x0=9 ∧ x1=9 ∧ x2=0 := by
  obtain ⟨_,_,_,ux0,_,bl0,_,e0,h0,ll0,ul0⟩ :=
    growingZeroGrow 2 _ _ _ _ f0 (by rfl) (by rfl)
  obtain ⟨_,_,_,_,_,bl1,d1,e1,ll1,ul1,lh1,uh1⟩ :=
    growingZeroOdd 3 _ _ _ _ f1 (by rfl) (by rfl)
  clear f0 f1
  change x0+0+0=10*q0.lo+x1 at e0
  change x0+q0.hi=10*1+q0.delay at h0
  change 10*q0.lo≤x0+0 at ll0
  change x0+0≤10*q0.lo+9 at ul0
  change 2*x1+1+q1.hi=10*q1.lo+10*1+x2 at e1
  change 10*q1.lo≤x1+1 at ll1
  change x1+1≤10*q1.lo+9 at ul1
  change 10*1≤x1+q1.hi at lh1
  change x1+q1.hi≤10*1+9 at uh1
  have eq1 : x1=9 := by omega
  have eq0 : x0=9 := by omega
  exact ⟨growingZeroPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    growingZeroPortEq _ 1 1 0 (by omega) (by omega) d1,
    eq0,eq1,by omega⟩

private theorem link_preserves_pair
    (p q : Profile) (x : Column) (i : Time)
    (hi : i.val%4=2) (hp : GrowingZeroPair p i)
    (h : Link p x q) (hq : ∀ k : Time, Valid k.val (q k)) :
    GrowingZeroPair q i := by
  have hn : (tick i).val%4=3 := by
    dsimp only [tick]
    omega
  have f0 := (growingZeroPhase i.val _ _ _ _).mp (h i)
  have f1 := (growingZeroPhase (tick i).val _ _ _ _).mp (h (tick i))
  simp only [hi,hp.1] at f0
  simp only [hn,hp.2] at f1
  have hh := local_pair _ _ _ _ _ f0 f1
    (hq i).2.1 (hq (tick i)).2.1
  exact ⟨hh.1,hh.2.1⟩

private theorem terminal_growing_delay_pos
    (t : Nat) (e : Fin 2) (ht : t%4=2) :
    0<(portFamily t e).delay := by
  have he : e.val≤1 := by have h := e.isLt; omega
  have hp : t%12=2 ∨ t%12=6 ∨ t%12=10 := by omega
  rcases hp with h | h | h
  · simpa only [portFamily,h] using (show 0<6-e.val from by omega)
  · simpa only [portFamily,h] using (show 0<8-e.val from by omega)
  · simpa only [portFamily,h] using (show 0<2-e.val from by omega)

theorem growing_zero_pair_no_terminal_cap
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (i : Time)
    (hi : i.val%4=2) (hp : GrowingZeroPair p i) :
    ¬ Joined cs p (fun k => portFamily k.val (E k)) := by
  intro ht
  induction cs generalizing p with
  | nil =>
    change p=(fun k => portFamily k.val (E k)) at ht
    have he := congrArg (fun a : Profile => (a i).delay) ht
    change (p i).delay=(portFamily i.val (E i)).delay at he
    have hz := congrArg Port.delay hp.1
    change (p i).delay=0 at hz
    have hb := terminal_growing_delay_pos i.val (E i) hi
    omega
  | cons x xs ih =>
    obtain ⟨m,hx,hm⟩ := ht
    have hv : ∀ k : Time, Valid k.val (m k) :=
      fun k => (joined_rows_physical E xs m hm k).1
    exact ih m (link_preserves_pair p m x i hi hp hx hv) hm

#print axioms growing_zero_pair_no_terminal_cap
end Rec0Rotation.CompactGrowingZeroPair
