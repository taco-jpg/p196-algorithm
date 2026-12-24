import P196.V3ProtectedFront.SourceCapture

/-! A list-normalization adapter for exact finite ordinary-source checks.
The initial word is the actual raw word defining SourceCapture.originalValue.
The iteration starts from its canonical digits, with no pairword time shift.
No saved numerical state or separately chosen carry is assumed. -/
namespace V3ProtectedFront.OriginalClockReach
open Agent120.Neutral LatticeBand
open V3ProtectedFront.Window
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def normDigits (P : List Nat) : List Nat :=
  let r := norm 10 P 0
  if r.2=0 then r.1 else r.1++[1]

def digitStep (D : List Nat) : List Nat := normDigits (pairs D)

def digitRun (D : List Nat) : Nat → List Nat
  | 0 => D
  | t+1 => digitStep (digitRun D t)

/-- Reuse the established actual decimal normalization theorem. -/
theorem digitStep_actual (N : Nat) (hN : 0<N) :
    digitStep (digits 10 N)=digits 10 (step 10 N) := by
  have h := (MultiCounterJunction.NoGo.digits_step_eq_norm
    10 N (by decide) hN).2
  simpa only [digitStep,normDigits] using h.symm

theorem digitRun_actual (N : Nat) (hN : 0<N) (t : Nat) :
    digitRun (digits 10 N) t=digits 10 (orbit 10 N t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [digitRun,ih]
    exact digitStep_actual (orbit 10 N t)
      (MultiCounterJunction.NoGo.orbit_pos 10 N hN t)

/-- The four stock choices are precisely (neutral,outer,inner):
(0,1,0), (9,1,2), (0,2,0), (9,3,2). -/
def neutral (i : Fin 4) : Nat := if i.val%2=0 then 0 else 9
def outer (i : Fin 4) : Nat := if i.val<2 then 1 else i.val
def inner (i : Fin 4) : Nat := if i.val%2=0 then 0 else 2

def seed (c : Fin 2) (i : Fin 4) : Nat :=
  SourceCapture.originalValue (neutral i) (outer i) (inner i) c

def rawSeed (c : Fin 2) (i : Fin 4) : List Nat :=
  MovingWall.mwtm (V3JunctionClosure.B 4) (V3JunctionClosure.U 4)
    (SourceCapture.originalJunction (neutral i) c)
    (V3JunctionClosure.V 4) (V3JunctionClosure.C 4) (outer i) (inner i)

theorem seed_eq_val_raw (c : Fin 2) (i : Fin 4) :
    seed c i=val 10 (rawSeed c i) := rfl

theorem seed_positive (c : Fin 2) (i : Fin 4) : 0<seed c i :=
  SourceCapture.original_value_positive (neutral i) (outer i) (inner i) c

def seedDigits (c : Fin 2) (i : Fin 4) : List Nat :=
  normDigits (rawSeed c i)

private theorem seed_carry_one :
    ∀ c : Fin 2,∀ i : Fin 4,(norm 10 (rawSeed c i) 0).2=1 := by
  decide +kernel

/-- Initial canonical digits are bound to the exact ordinary source. -/
theorem seed_digits (c : Fin 2) (i : Fin 4) :
    digits 10 (seed c i)=seedDigits c i := by
  rw [seed_eq_val_raw]
  have hg := seed_carry_one c i
  have h := digits_of_norm 10 (by decide) (rawSeed c i)
    (norm 10 (rawSeed c i) 0).1 (norm 10 (rawSeed c i) 0).2 rfl
    (by omega) (by intro hz; omega)
  exact h

/-- These are selected reached times, not assertions of earliest events.
c=0 is U0++[16,4,7], c=1 is U0++[7]. -/
def reachTime (c : Fin 2) (i : Fin 4) : Nat :=
  88*outer i+79+(if c.val=0 then 275 else 293)

def targetPrefix (c : Fin 2) : List Nat :=
  if c.val=0 then [8,9,0] else [8,8]

def reachedDigits (c : Fin 2) (i : Fin 4) : List Nat :=
  digitRun (seedDigits c i) (reachTime c i)

theorem reachedDigits_actual (c : Fin 2) (i : Fin 4) :
    reachedDigits c i=digits 10 (orbit 10 (seed c i) (reachTime c i)) := by
  rw [reachedDigits,←seed_digits c i]
  exact digitRun_actual (seed c i) (seed_positive c i) (reachTime c i)

#print axioms digitStep_actual
#print axioms digitRun_actual
#print axioms seed_eq_val_raw
#print axioms seed_positive
#print axioms seed_digits
#print axioms reachedDigits_actual
end V3ProtectedFront.OriginalClockReach

