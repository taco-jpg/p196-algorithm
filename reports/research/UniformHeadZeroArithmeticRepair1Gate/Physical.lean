import P196.UniformHeadZeroCut.Main
import P196.FixedTraceK4Cut.Thin

/-! Full acceptance on the original eight physical frames supplies the
new free-second-coefficient obstruction. The generic four-cell necessity
theorem is reused unchanged. The ninth row remains independent. -/
namespace N76UniformHeadZeroCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def capSecond (W : List Nat) : Nat := W.tail.headD 0

def PhysicalRow (W : Nat → List Nat) (i : Nat) : Prop :=
  let p := parameters i (capSecond (W i)) (capSecond (W (i+1)))
  Accept
    (rightFrame (N76FixedTraceK4Cut.intervalFrame i) (p.value/10)
      ((p.value+p.value/10)%10) p.nextValue)
    ([p.value,p.value]++W i) ([p.nextValue,p.nextValue]++W (i+1))

private theorem coefficient_bound (W : List Nat) (h : bounded W) (j : Nat) :
    (W.drop j).headD 0≤18 := by
  have hd : bounded (W.drop j) := fun x hx => h x (List.mem_of_mem_drop hx)
  cases he : W.drop j with
  | nil => simp [he]
  | cons a T =>
    have ha := hd a (by simp [he])
    simpa [he] using ha

/-- These are the original frame68..75 lengths, with no replacement clock. -/
private theorem original_interval_geometry : ∀ i : Fin 8,
    (N76FixedTraceK4Cut.intervalFrame i.val).highLeft0.length=
      (if high i.val then 1 else 0) ∧
    (N76FixedTraceK4Cut.intervalFrame i.val).targetLeft.length=
      (if moving i.val then 1 else 0) := by
  decide +kernel

private theorem successor_head (W : Nat → List Nat)
    (heads : ∀ i, i<8 → (W i).headD 0=value i)
    (last : (W 8).headD 0=0) (i : Nat) (hi : i<8) :
    (W (i+1)).headD 0=nextHead i := by
  by_cases h7 : i=7
  · simpa [h7,nextHead] using last
  have hn := heads (i+1) (by omega)
  have hv : value (i+1)=nextHead i := by
    have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases hc with h | h | h | h | h | h | h <;> simp [h,value,nextHead]
  exact hn.trans hv

private theorem physical_row_step (W : Nat → List Nat)
    (widths : ∀ i, i<8 → 5≤(W i).length)
    (lastWidth : 4≤(W 8).length)
    (heads : ∀ i, i<8 → (W i).headD 0=value i)
    (last : (W 8).headD 0=0)
    (h : ∀ i, i<8 → PhysicalRow W i) (i : Nat) (hi : i<8) :
    let p := parameters i (capSecond (W i)) (capSecond (W (i+1)))
    N76FixedTraceK4Cut.actualPort p (W i)≤18 ∧
    N76FixedTraceK4Cut.actualIngress p (N76FixedTraceK4Cut.intervalFrame i) (W i)≤1 ∧
    N76FixedTraceK4Cut.Step p (((W i).drop 2).headD 0) (((W i).drop 3).headD 0)
      (N76FixedTraceK4Cut.actualPort p (W i))
      (N76FixedTraceK4Cut.actualIngress p (N76FixedTraceK4Cut.intervalFrame i) (W i))
      (((W (i+1)).drop 2).headD 0) (((W (i+1)).drop 3).headD 0) := by
  let p := parameters i (capSecond (W i)) (capSecond (W (i+1)))
  have htarget : 4≤(W (i+1)).length := by
    by_cases hn : i+1<8
    · have hw := widths (i+1) hn
      omega
    · have hn8 : i+1=8 := by omega
      simpa only [hn8] using lastWidth
  have hg := original_interval_geometry ⟨i,hi⟩
  have hin := (table_shape ((N76FixedTraceK4Cut.originalPhase i).val%76)
    (Nat.mod_lt _ (by decide))).highIn
  have hc := N76FixedTraceK4Cut.accepted_right_step p
    (N76FixedTraceK4Cut.intervalFrame i) (W i) (W (i+1))
    (widths i hi) htarget hin
    (by simpa [p,parameters] using hg.1)
    (by simpa [p,parameters,N76FixedTraceK4Cut.Params.shift] using hg.2)
    (heads i hi) rfl (successor_head W heads last i hi) rfl (h i hi)
  have hp : p.portCount≤19 := by
    cases hm : p.moving <;> simp [N76FixedTraceK4Cut.Params.portCount,hm]
  exact ⟨by omega,by omega,hc.2.2⟩

/-- Every second coefficient in the eight source rows is free. Actual
suffix carries are supplied by full acceptance, not chosen independently.
The final target may be a distinct row in a longer original-clock path. -/
theorem actual_eight_edges_positive_second (W : Nat → List Nat)
    (bounds : ∀ i, i<9 → bounded (W i))
    (widths : ∀ i, i<8 → 5≤(W i).length)
    (lastWidth : 4≤(W 8).length)
    (heads : ∀ i, i<8 → (W i).headD 0=value i)
    (last : (W 8).headD 0=0)
    (h : ∀ i, i<8 → PhysicalRow W i) :
    0<capSecond (W 8) := by
  let B := fun i => capSecond (W i)
  let C := fun i => ((W i).drop 2).headD 0
  let D := fun i => ((W i).drop 3).headD 0
  let P := fun i => parameters i (B i) (B (i+1))
  let E := fun i => N76FixedTraceK4Cut.actualPort (P i) (W i)
  let K := fun i => N76FixedTraceK4Cut.actualIngress (P i)
    (N76FixedTraceK4Cut.intervalFrame i) (W i)
  apply eight_literal_edges_positive_second B C D E K
  · intro i hi
    exact ⟨coefficient_bound (W i) (bounds i hi) 1,
      coefficient_bound (W i) (bounds i hi) 2,
      coefficient_bound (W i) (bounds i hi) 3⟩
  · intro i hi
    exact (physical_row_step W widths lastWidth heads last h i hi).1
  · intro i hi
    exact (physical_row_step W widths lastWidth heads last h i hi).2.1
  · intro i hi
    exact (physical_row_step W widths lastWidth heads last h i hi).2.2

#print axioms actual_eight_edges_positive_second
end N76UniformHeadZeroCut
