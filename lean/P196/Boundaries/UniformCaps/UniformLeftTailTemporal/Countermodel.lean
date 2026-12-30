import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker

/-! A countermodel to the proposed inference from a two-coefficient tail
relaxation to an entirely uniform returning suffix. The actual 76-frame
high-alignment and target-shift clock is retained, and all 228 temporal
edges close. The predecessor third coefficient and its inward carry are
existential edge data; neither a finite physical cap nor its exterior
boundary is supplied. This is not a decimal return certificate. -/
namespace N76UniformLeftTailTemporal
open N76UniformCapGluing N76LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Last two source coefficients z,x; third predecessor w with inward carry k.
Last two target coefficients z',x'; H selects high-left pad, m target-left
border. Only the last four/five output cells are recorded here. -/
def TwoTailStep (H m : Bool) (u z x w k z' x' : Nat) : Prop :=
  let c := u/10
  let d := (u+c)%10
  let a := (w+k)/10
  let b := (z+a)/10
  let e := (x+b)/10
  u≤18 ∧ z≤18 ∧ x≤18 ∧ w≤18 ∧ k≤1 ∧ z'≤18 ∧ x'≤18 ∧
  (if m then x' else d+d) = (u+e)%10 + (if H then (x+c)%10 else d) ∧
  (m=false → x'=(x+b)%10+(if H then (z+(x+c)/10)%10 else (x+c)%10)) ∧
  z' = if m then (x+b)%10+(if H then (z+(x+c)/10)%10 else (x+c)%10)
       else (z+a)%10+(if H then (w+(z+(x+c)/10)/10)%10 else (z+(x+c)/10)%10)

def rowData : List (Nat × Nat × Nat × Nat) :=
  [(6,2,9,1),(16,8,9,1),(13,17,0,0),(4,12,9,0),
   (9,5,10,1),(0,15,18,1),(2,11,0,1),(2,4,18,1)]

def closingData : List (Nat × Nat × Nat × Nat) :=
  [(8,8,9,0),(17,16,9,1),(16,14,4,0),(11,12,0,0)]

def tailRow (t : Nat) : Nat × Nat × Nat × Nat :=
  if t<8 then rowData.getD t (0,0,0,0)
  else if 224≤t ∧ t<228 then closingData.getD (t-224) (0,0,0,0)
  else (sixValue 0 t,sixValue 0 t,sixValue 0 t,sixCarry 0 t)

def tailStepAt (t : Nat) : Prop :=
  let f := tableFrame (t%76)
  let row := tailRow t
  let nex := tailRow ((t+1)%228)
  TwoTailStep (decide (f.highLeft0.length=1)) (decide (f.targetLeft.length=1))
    (sixValue 0 t) row.1 row.2.1 row.2.2.1 row.2.2.2 nex.1 nex.2.1

/-- The explicit relaxed witness passes every actual clock phase, including
phase227 targeting row0. No full cap realization is claimed. -/
theorem relaxed_228_return : ∀ t : Fin 228, tailStepAt t.val := by
  unfold tailStepAt TwoTailStep
  decide +kernel

/-- The last coefficient differs from bulk at an intermediate phase. -/
theorem relaxed_nonuniform : (tailRow 3).2.1 ≠ sixValue 0 3 := by
  decide +kernel

/-- Even at phase zero only the last coefficient is uniform in this
countermodel: the preceding coefficient is6, rather than bulk2. -/
theorem relaxed_root_second_nonuniform :
    (tailRow 0).2.1=sixValue 0 0 ∧ (tailRow 0).1≠sixValue 0 0 := by
  decide +kernel

/-- Temporal closure of this two-tail relation does not force an all-phase
uniform suffix. This limitation preserves the missing physical premises. -/
theorem tail_relation_does_not_force_uniform :
    (∀ t : Fin 228, tailStepAt t.val) ∧
    ¬ (∀ t : Fin 228, (tailRow t.val).2.1 = sixValue 0 t.val) := by
  refine ⟨relaxed_228_return, ?_⟩
  intro h
  exact relaxed_nonuniform (h ⟨3, by decide⟩)

#print axioms relaxed_228_return
#print axioms relaxed_nonuniform
#print axioms relaxed_root_second_nonuniform
#print axioms tail_relation_does_not_force_uniform
end N76UniformLeftTailTemporal
