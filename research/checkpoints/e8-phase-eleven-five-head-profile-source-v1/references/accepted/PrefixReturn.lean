import P196.NeutralNineCap.EightBulkPrefixLift
import P196.NeutralNineCap.EightBulkWidth

/-! Complete physical returns give periodic walks in the exact prefix relation.
The original 304*k closing edge, every independent physical row, and the
reverse carry of the same omitted source tail are retained. No graph census
or head-rigidity hypothesis is proved by this transport module. -/
namespace NeutralNineCap.EightBulkPrefixReturn

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkPrefixLift

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000
set_option profiler true
set_option trace.profiler.threshold 1

def periodicRow (period : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  R (t%period)

def prefixRow (depth period : Nat) (R : Nat → List Nat) (t : Nat) : List Nat :=
  (periodicRow period R t).take depth

def omittedCarry (depth period : Nat) (R : Nat → List Nat) (t : Nat) : Nat :=
  exitCarry ((periodicRow period R t).drop depth).reverse (rightFrameAt t).highIn

/-- This relation records a whole finite-period walk, not just one lap.
The target inlet is the inlet of its own actual row when that row is used
as a source. Every edge uses the same two prefix functions. -/
def PeriodicPrefixWalk (depth k : Nat) (P : Nat → List Nat) (b : Nat → Nat) : Prop :=
  (∀ t, (P t).length=depth ∧ bounded (P t) ∧ b t≤1) ∧
  (∀ t, Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t)) ∧
  (∀ t, P (t+304*k)=P t ∧ b (t+304*k)=b t)

/-- The exact remaining finite-certificate obligation. It is not assumed
by the physical projection theorem and is not established in this file. -/
def HeadRigid (depth : Nat) : Prop :=
  ∀ k P b, 0<k → PeriodicPrefixWalk depth k P b →
    ∀ t, (P t).headD 0=(word t).headD 0

private theorem cut_zero_return (k : Nat) (R : Nat → List Nat)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    ReturningRightCapsAt (304*k) 0 R := by
  intro t ht
  have ha := h t ht
  rw [existingEightCutWordNext t] at ha
  simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,
    Nat.zero_mod,Nat.add_zero] using ha

private theorem periodic_edge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    Accept (rightFrameAt t)
      (word t++periodicRow (304*k) R t)
      (word (t+1)++periodicRow (304*k) R (t+1)) := by
  let j := t%(304*k)
  have hj : j<304*k := Nat.mod_lt _ (by omega)
  have hc : j%304=t%304 :=
    Nat.mod_mod_of_dvd t (show 304∣304*k from ⟨k,rfl⟩)
  have hcn : (j+1)%304=(t+1)%304 := by
    simp only [Nat.add_mod,Nat.mod_mod,hc]
  have hs : (j+1)%(304*k)=(t+1)%(304*k) := by
    simp only [j,Nat.add_mod,Nat.mod_mod]
  have ha := h j hj
  rw [existingEightCutWordNext j] at ha
  have hf := existingEightCutFrameCongr j t hc
  have hw := existingEightCutWordCongr j t hc
  have hwn := existingEightCutWordCongr (j+1) (t+1) hcn
  simpa only [hf,hw,hwn,hs,periodicRow,j] using ha

private theorem periodic_width (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) :
    (periodicRow (304*k) R t).length=(R 0).length :=
  returning_right_caps_width (304*k) 0 R (cut_zero_return k R h)
    (t%(304*k)) (Nat.mod_lt _ (by omega))

private theorem frame_high_bound (t : Nat) : (rightFrameAt t).highIn≤1 := by
  exact (table_shape (t%76) (Nat.mod_lt _ (by decide))).highIn

/-- The actual omitted tail supplies a binary inlet at every row. The
source coefficient bounds come from complete physical acceptance. -/
theorem returning_prefix_walk (depth k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hdepth : depth≤(R 0).length) :
    PeriodicPrefixWalk depth k (prefixRow depth (304*k) R)
      (omittedCarry depth (304*k) R) := by
  have hlen (t : Nat) : (prefixRow depth (304*k) R t).length=depth := by
    simp only [prefixRow,List.length_take,periodic_width k R hk h t,
      Nat.min_eq_left hdepth]
  refine ⟨?_,?_,?_⟩
  · intro t
    have ha := periodic_edge k R hk h t
    refine ⟨hlen t,?_,?_⟩
    · intro x hx
      exact ha.1 x (List.mem_append_right _ (List.mem_of_mem_take hx))
    · exact exit_bound _ _ (frame_high_bound t)
        (fun x hx => ha.1 x (List.mem_append_right _
          (List.mem_of_mem_drop (List.mem_reverse.mp hx))))
  · intro t
    have ha := periodic_edge k R hk h t
    apply EightBulkPrefixLift.actual_prefix_step t
      (prefixRow depth (304*k) R t) (prefixRow depth (304*k) R (t+1))
      ((periodicRow (304*k) R t).drop depth)
      ((periodicRow (304*k) R (t+1)).drop depth)
      (omittedCarry depth (304*k) R t)
    · rw [hlen t,hlen (t+1)]
    · simpa only [prefixRow,List.take_append_drop] using ha
    · rfl
  · intro t
    have hm : (t+304*k)%(304*k)=t%(304*k) := by
      simp only [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    have hp : (304*k)%304=0 := by
      simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
    have hc : (t+304*k)%304=t%304 := by
      simp only [Nat.add_mod,hp,Nat.add_zero,Nat.mod_mod]
    have hf := existingEightCutFrameCongr (t+304*k) t hc
    constructor
    · simp only [prefixRow,periodicRow,hm]
    · simp only [omittedCarry,periodicRow,hm,hf]

private theorem head_take (depth : Nat) (hpos : 0<depth) (W : List Nat) :
    (W.take depth).headD 0=W.headD 0 := by
  cases depth with
  | zero => omega
  | succ d => cases W <;> rfl

/-- A future verified finite-graph head certificate applies to every
physical row of an arbitrary positive multi-lap return of sufficient
width. The certificate itself remains an explicit premise. -/
theorem returning_heads_of_prefix_rigidity (depth : Nat) (hpos : 0<depth)
    (hrigid : HeadRigid depth) (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hdepth : depth≤(R 0).length) :
    ∀ t, t<304*k → (R t).headD 0=(word t).headD 0 := by
  intro t ht
  have hh := hrigid k _ _ hk (returning_prefix_walk depth k R hk h hdepth) t
  simpa only [prefixRow,periodicRow,Nat.mod_eq_of_lt ht,head_take depth hpos] using hh

#print axioms returning_prefix_walk
#print axioms returning_heads_of_prefix_rigidity
end NeutralNineCap.EightBulkPrefixReturn
