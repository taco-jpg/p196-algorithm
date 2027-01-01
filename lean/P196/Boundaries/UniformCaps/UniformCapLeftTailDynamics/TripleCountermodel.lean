import P196.Boundaries.UniformCaps.UniformLeftTailTemporal.Countermodel

/-! A coherent three-column projected loop with a nonuniform root pair.
The fourth coefficient and its preceding inlet remain edge-local data.
All three retained columns are shared across consecutive228-clock edges.
This supplies neither evolving earlier material nor a physical cap. -/
namespace UniformCapLeftTailTriples
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformLeftTailTemporal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The same fourth source v supplies the low inlet into w and the high
digit in a shifted stationary third-target equation. -/
def ThreeTailStep (H m : Bool) (u v w z x inlet w' z' x' : Nat) : Prop :=
  let c := u/10
  let k := (v+inlet)/10
  let a := (w+k)/10
  let hx := (x+c)/10
  let hz := (z+hx)/10
  v≤18 ∧ inlet≤1 ∧ w'≤18 ∧ TwoTailStep H m u z x w k z' x' ∧
  w' = if m then
    (z+a)%10 + (if H then (w+hz)%10 else (z+hx)%10)
  else (w+k)%10 +
    (if H then (v+(w+hz)/10)%10 else (w+hz)%10)

structure Row where
  w : Nat
  z : Nat
  x : Nat
  v : Nat
  inlet : Nat

def initialRows : List Row :=
  [⟨6,6,2,0,0⟩,⟨6,12,8,9,1⟩,⟨14,4,17,2,0⟩,
   ⟨7,9,12,0,0⟩,⟨15,9,5,9,0⟩,⟨5,5,15,10,1⟩,
   ⟨11,11,11,2,0⟩]

def closingRows : List Row :=
  [⟨2,2,2,0,0⟩,⟨2,4,4,9,1⟩,⟨5,8,8,1,0⟩,
   ⟨6,13,16,16,1⟩,⟨14,7,14,14,1⟩,⟨10,12,12,10,1⟩]

def row (t : Nat) : Row :=
  if t<7 then initialRows.getD t ⟨0,0,0,0,0⟩
  else if 222≤t ∧ t<228 then closingRows.getD (t-222) ⟨0,0,0,0,0⟩
  else ⟨sixValue 0 t,sixValue 0 t,sixValue 0 t,sixValue 0 t,sixCarry 0 t⟩

def tripleStepAt (t : Nat) : Prop :=
  let f := tableFrame (t%76)
  let source := row t
  let target := row ((t+1)%228)
  ThreeTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
    (sixValue 0 t) source.v source.w source.z source.x source.inlet
    target.w target.z target.x

/-- Only24 distinct uniform arithmetic cases are evaluated. The physical
shift/crop flags are supplied later without expanding tableFrame. -/
private theorem uniform_row_certificate : ∀ (i : Fin 6) (H m : Bool),
    let u := sixCycle.getD i.val 0
    let c := u/10
    let d := (u+c)%10
    let v := d+d
    ThreeTailStep H m u u u u u c v v v ∧
      (let W := window [u,u,u,u,u,u] c c [d]
        (if H then [0] else []) (if H then [] else [d])
       let T := [v,v,v,v,v]
       if m then W.reverse.take 5=T.reverse
       else W.reverse.take 6=(T++[v]).reverse) := by
  unfold ThreeTailStep TwoTailStep
  decide +kernel

private theorem row_uniform (t : Nat) (h7 : 7≤t) (h222 : t<222) :
    row t=⟨sixValue 0 t,sixValue 0 t,sixValue 0 t,sixValue 0 t,sixCarry 0 t⟩ := by
  have hfront : ¬ t<7 := by omega
  have hclosing : ¬ (222≤t ∧ t<228) := by omega
  simp only [row,if_neg hfront,if_neg hclosing]

private theorem cover_clock (P : Nat → Prop)
    (hfront : ∀ i : Fin 7, P i.val)
    (htail : ∀ i : Fin 7, P (221+i.val))
    (hmiddle : ∀ t : Nat, 7≤t → t≤220 → P t) :
    ∀ t : Fin 228, P t.val := by
  intro t
  by_cases hf : t.val<7
  · exact hfront ⟨t.val,hf⟩
  · by_cases ht : 221≤t.val
    · have hi : t.val-221<7 := by have hb := t.isLt; omega
      have he : 221+(t.val-221)=t.val := by omega
      simpa only [he] using htail ⟨t.val-221,hi⟩
    · exact hmiddle t.val (by omega) (by omega)

private theorem triple_front_checked : ∀ i : Fin 7, tripleStepAt i.val := by
  unfold tripleStepAt ThreeTailStep TwoTailStep
  decide +kernel

private theorem triple_tail_checked : ∀ i : Fin 7, tripleStepAt (221+i.val) := by
  unfold tripleStepAt ThreeTailStep TwoTailStep
  decide +kernel

private theorem triple_uniform_middle (t : Nat) (h7 : 7≤t) (h220 : t≤220) :
    tripleStepAt t := by
  have ht1 : t+1<228 := by omega
  have hs := row_uniform t h7 (by omega)
  have hn := row_uniform (t+1) (by omega) (by omega)
  have hv : sixValue 0 (t+1)=sixDigit 0 t+sixDigit 0 t := by
    simpa only [Nat.mod_eq_of_lt ht1] using six_next228 0 t
  simp only [tripleStepAt,Nat.mod_eq_of_lt ht1,hs,hn,hv]
  simpa only [sixValue,sixCarry,sixDigit,Nat.add_zero] using
    (uniform_row_certificate ⟨t%6,Nat.mod_lt _ (by decide)⟩
      (decide ((tableFrame (t%76)).highLeft0.length=1))
      (decide ((tableFrame (t%76)).targetLeft.length=1))).1

/-- Every algebraic triple transition is checked on the original clock,
including227→0. The fourth source coefficient is not temporally shared. -/
theorem triple_228_return : ∀ t : Fin 228, tripleStepAt t.val := by
  exact cover_clock tripleStepAt triple_front_checked triple_tail_checked
    triple_uniform_middle

/-- Independent direct normalization of the retained suffix. The dummy
left high pad is outside the inspected suffix; no exterior guard is claimed. -/
def rawSuffixAt (t : Nat) : Prop :=
  let f := tableFrame (t%76)
  let H := decide (f.highLeft0.length=1)
  let m := decide (f.targetLeft.length=1)
  let source := row t
  let target := row ((t+1)%228)
  let u := sixValue 0 t
  let c := sixCarry 0 t
  let d := sixDigit 0 t
  let W := window [source.v,source.w,source.z,source.x,u,u]
    source.inlet c [d] (if H then [0] else []) (if H then [] else [d])
  let T := [target.w,target.z,target.x,d+d,d+d]
  if m then W.reverse.take 5=T.reverse
  else W.reverse.take 6=(T++[d+d]).reverse

private theorem raw_front_checked : ∀ i : Fin 7, rawSuffixAt i.val := by
  unfold rawSuffixAt
  decide +kernel

private theorem raw_tail_checked : ∀ i : Fin 7, rawSuffixAt (221+i.val) := by
  unfold rawSuffixAt
  decide +kernel

private theorem raw_uniform_middle (t : Nat) (h7 : 7≤t) (h220 : t≤220) :
    rawSuffixAt t := by
  have ht1 : t+1<228 := by omega
  have hs := row_uniform t h7 (by omega)
  have hn := row_uniform (t+1) (by omega) (by omega)
  have hv : sixValue 0 (t+1)=sixDigit 0 t+sixDigit 0 t := by
    simpa only [Nat.mod_eq_of_lt ht1] using six_next228 0 t
  simp only [rawSuffixAt,Nat.mod_eq_of_lt ht1,hs,hn,hv]
  simpa only [sixValue,sixCarry,sixDigit,Nat.add_zero] using
    (uniform_row_certificate ⟨t%6,Nat.mod_lt _ (by decide)⟩
      (decide ((tableFrame (t%76)).highLeft0.length=1))
      (decide ((tableFrame (t%76)).targetLeft.length=1))).2

theorem raw_suffix_228_return : ∀ t : Fin 228, rawSuffixAt t.val := by
  exact cover_clock rawSuffixAt raw_front_checked raw_tail_checked
    raw_uniform_middle

/-- The root penultimate coefficient is6 on bulk2, despite coherent thirds. -/
theorem root_nonuniform_pair :
    (row 0).w=6 ∧ (row 0).z=6 ∧ (row 0).x=2 ∧
    (row 0).z≠sixValue 0 0 := by decide +kernel

/-- The last column is nonuniform at the immediately following phase. -/
theorem intermediate_nonuniform_last :
    (row 1).x=8 ∧ (row 1).x≠sixValue 0 1 := by decide +kernel

#print axioms triple_228_return
#print axioms raw_suffix_228_return
#print axioms root_nonuniform_pair
#print axioms intermediate_nonuniform_last

end UniformCapLeftTailTriples
