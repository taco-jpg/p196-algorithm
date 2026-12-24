import P196.Direct196Overflow.AZeroTenLayerData

/-!
Mask extension of the ORIGINAL ten Agent107 rows and exact finite
middle normalization. No all-width or ordinary-orbit conclusion is
asserted here. The new public completeness alias in TenLayerModel
delegates to its existing private proof without changing that proof.
-/
namespace Direct196Overflow.AZeroMaskedCentre
open Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

structure MaskedNode where
  base : Node
  mask : Nat
  deriving DecidableEq

/-- Bits1,2,4 record high coefficients in K,I,G respectively. -/
def columnMask (xs : List Nat) : Nat :=
  (if 10 ≤ xs.getD 3 0 then 1 else 0) +
  (if 10 ≤ xs.getD 5 0 then 2 else 0) +
  (if 10 ≤ xs.getD 7 0 then 4 else 0)

def middleMask (row : Nat) (xs : List Nat) : Nat :=
  if xs.any (fun x => decide (10 ≤ x)) then
    if row = 3 then 1 else if row = 5 then 2 else if row = 7 then 4 else 0
  else 0

def initialMasked : MaskedNode := ⟨initialNode,0⟩

/-- The outputs retained by advance also determine the exact mask.
There is no independent choice of coefficients for successive rows. -/
def maskedNexts (spec : Spec) (s : MaskedNode) : List MaskedNode :=
  (List.range 19).flatMap fun a =>
    (advance s.base.ports spec.fixed a).flatMap fun c =>
      (routeChoices spec.routeActive s.base.route (c.2.getD 5 0)).map
        (fun rho => ⟨⟨c.1,rho⟩,s.mask ||| columnMask c.2⟩)

def OriginalMaskedStep (spec : Spec) (s t : MaskedNode) : Prop :=
  ∃ a xs, a ≤ 18 ∧
    RawColumn spec.fixed s.base.ports t.base.ports (a :: xs) ∧
    t.base.route ∈ routeChoices spec.routeActive s.base.route
      ((a :: xs).getD 5 0) ∧
    t.mask = s.mask ||| columnMask (a :: xs)

/-- Reuses the exact original RawColumn completeness proof. -/
theorem original_masked_step_complete (spec : Spec) (s t : MaskedNode)
    (h : OriginalMaskedStep spec s t) : t ∈ maskedNexts spec s := by
  obtain ⟨a,xs,ha,hcolumn,hroute,hmask⟩ := h
  unfold maskedNexts
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  have hc : (t.base.ports,a :: xs) ∈ advance s.base.ports spec.fixed a :=
    raw_column_advance_complete hcolumn
  refine ⟨(t.base.ports,a :: xs),hc,?_⟩
  apply List.mem_map.mpr
  refine ⟨t.base.route,hroute,?_⟩
  cases t with
  | mk base mask =>
    cases base with
    | mk ports route =>
      change mask = s.mask ||| columnMask (a :: xs) at hmask
      exact congrArg (fun z => (⟨⟨ports,route⟩,z⟩ : MaskedNode)) hmask.symm

/-- Normalize precisely the unconsumed middle, starting at the saved
low carry. The second result is the carry meeting the saved high port. -/
def normalizeMiddle : List Nat → Nat → List Nat × Nat
  | [],c => ([],c)
  | x :: xs,c =>
      let tail := normalizeMiddle xs ((x+c)/10)
      ((x+c)%10 :: tail.1,tail.2)

def pairedMiddle (digits : List Nat) : List Nat :=
  List.zipWith (fun a b => a+b) digits digits.reverse

def delayedMiddle (s : FState) (digits : List Nat) : List Nat :=
  digits ++ if s.overflow = 0 then [] else [s.delay.toNat]

def middleStep (s : FState) (xs : List Nat) : Option (List Nat) :=
  let out := normalizeMiddle xs s.low
  if out.2 = s.high then some (pairedMiddle (delayedMiddle s out.1))
  else none

/-- All ten carry meetings are mandatory. The last middle is binary D. -/
def finishMiddle : Nat → List FState → List Nat → Nat → Option Nat
  | _,[],xs,mask =>
      if xs.all (fun a => decide (a = 0 ∨ a = 11)) then some mask else none
  | row,s :: ss,xs,mask =>
      match middleStep s xs with
      | none => none
      | some ys => finishMiddle (row+1) ss ys (mask ||| middleMask row xs)

/-- Zero encodes even R;1..10 encode odd R centre digits0..9. -/
def seedMiddle (choice : Nat) : List Nat :=
  if choice = 0 then [] else [2*(choice-1)]

def centreResult (s : MaskedNode) (choice : Nat) : Option Nat :=
  finishMiddle 0 s.base.ports (seedMiddle choice) s.mask

/-- An explicit physical middle witness. The high carry is checked at
every row before its normalized digits are paired for the successor.
The row count and actual overflow flags stay in the supplied states. -/
inductive MiddleTrace : Nat → List FState → List Nat → Nat → Nat → Prop where
  | nil (row mask : Nat) (xs : List Nat)
      (hbinary : xs.all (fun a => decide (a = 0 ∨ a = 11)) = true) :
      MiddleTrace row [] xs mask mask
  | cons {row mask final : Nat} {s : FState} {ss : List FState}
      {xs : List Nat}
      (hcarry : (normalizeMiddle xs s.low).2 = s.high)
      (tail : MiddleTrace (row+1) ss
        (pairedMiddle (delayedMiddle s (normalizeMiddle xs s.low).1))
        (mask ||| middleMask row xs) final) :
      MiddleTrace row (s :: ss) xs mask final

theorem middle_trace_result {row mask final : Nat}
    {ports : List FState} {xs : List Nat}
    (h : MiddleTrace row ports xs mask final) :
    finishMiddle row ports xs mask = some final := by
  induction h with
  | nil row mask xs hbinary =>
      simp [finishMiddle,hbinary]
  | @cons row mask final s ss xs hcarry tail ih =>
      simpa only [finishMiddle,middleStep,if_pos hcarry] using ih

#print axioms original_masked_step_complete
#print axioms middle_trace_result
end Direct196Overflow.AZeroMaskedCentre
