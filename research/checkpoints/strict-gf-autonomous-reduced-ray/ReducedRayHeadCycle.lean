import Std

/-! Necessary exterior arithmetic for the autonomous reduced-ray macro.
The original-ray connection uses the affine/reduced column equations;
no finite seed or closure of full rays is asserted. -/
namespace ReducedRayHeadCycle

abbrev State := Fin 120
abbrev Bit := Fin 2
abbrev Digits := Nat × Nat × Nat × Nat

/-- (high first, low first, high second, low second). The first pair has
    high digit at most eight; each pair is equal or opposite 0/9. -/
def digits (s : State) : Digits :=
  let a := s.val / 12
  let b := s.val % 12
  let x := if a < 9 then a else 0
  let l := if a < 9 then a else 9
  let y := if b < 10 then b else if b=10 then 0 else 9
  let z := if b < 10 then b else if b=10 then 9 else 0
  (x,l,y,z)

def firstCode (x l : Nat) : Option Nat :=
  if x=l ∧ x≤8 then some x
  else if x=0 ∧ l=9 then some 9 else none

def secondCode (y z : Nat) : Option Nat :=
  if y=z ∧ y≤9 then some y
  else if y=0 ∧ z=9 then some 10
  else if y=9 ∧ z=0 then some 11 else none

def makeState (x l y z : Nat) : Option State :=
  match firstCode x l, secondCode y z with
  | some a, some b =>
      if h : a*12+b<120 then some ⟨a*12+b,h⟩ else none
  | _, _ => none

/-- d is the affine incoming carry into the high second digit.
    h is the reversal-add incoming carry into the high second digit.
    Both must be genuine bits in a physical ray. We allow both bits
    independently, so this is only a necessary exterior relation. -/
def next (s : State) (d h : Bit) : Option State :=
  let (x,l,y,z) := digits s
  let A0 := (l+2)%10
  let A1 := (l+z+(l+2)/10)%10
  let H1 := (x+y+d.val)%10
  let H0 := x+1+(x+y+d.val)/10
  if H0>=10 then none else
    let q0 := A0+H0
    let q1 := A1+H1
    let c0 := q0/10
    let c1 := (q1+c0)/10
    let b1 := (q1+h.val)/10
    let b0 := (q0+b1)/10
    makeState (q0-9*c0) (q0-9*b0) (q1-9*c1) (q1-9*b1)

def deadRank : List Nat := [1,1,1,7,7,1,1,6,7,7,7,7,4,7,7,7,4,7,6,7,7,5,4,4,1,1,1,2,1,1,1,1,1,1,1,1,0,0,0,0,0,0,5,7,7,7,0,7,2,2,3,2,2,2,1,1,1,7,2,7,4,3,3,2,7,5,4,7,7,7,3,5,4,3,3,3,2,2,1,1,2,2,4,2,1,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,2,2,2,3,2,2,7,2,2]
def liveDistance : List Nat := [8,8,8,1,6,8,8,8,6,7,3,3,8,0,2,4,8,1,8,3,4,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0,5,2,8,2,8,8,8,8,8,8,8,8,8,0,8,6,8,8,8,8,0,8,8,1,2,3,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,3,8,8]
def rank (s : State) : Nat := deadRank.getD s.val 7
def dist (s : State) : Nat := liveDistance.getD s.val 8
def cycleNext (s : State) : State :=
  if s=13 then 64 else if s=64 then 57 else if s=57 then 43 else 13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rank_bound : ∀ s : State, rank s≤7 ∧ (rank s=7 → dist s≤7) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem encode_decode : ∀ s : State,
    let (x,l,y,z) := digits s
    makeState x l y z=some s := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle_codes : ∀ s : State, dist s=0 ↔
    s=13 ∨ s=64 ∨ s=57 ∨ s=43 := by decide

def CertPred (s : State) (v : Option State) : Prop :=
    match v with
    | none => True
    | some t =>
      (rank s<7 → rank t<rank s) ∧
      (rank s=7 → rank t=7 →
         (dist s=0 → dist t=0 ∧ t=cycleNext s) ∧
         (0<dist s → dist t<dist s))

instance (s : State) (v : Option State) : Decidable (CertPred s v) := by
  cases v <;> unfold CertPred <;> infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_certificate : ∀ (s : State) (d h : Bit),
    CertPred s (next s d h) := by decide

def Trace (s : Nat → State) : Prop :=
  ∀ t, ∃ d h : Bit, next (s t) d h=some (s (t+1))

theorem trace_live (s : Nat→State) (hs : Trace s) : ∀ t, rank (s t)=7 := by
  have noDead : ∀ k t, rank (s t)=k → k<7 → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro t he hk
      obtain ⟨d,h,hh⟩ := hs t
      have hc := local_certificate (s t) d h
      rw [hh] at hc
      simp only [CertPred] at hc
      have hl := hc.1 (by omega)
      exact ih (rank (s (t+1))) (by omega) (t+1) rfl (by omega)
  intro t
  have hb := (rank_bound (s t)).1
  by_cases h : rank (s t)=7
  · exact h
  · exact False.elim (noDead _ t rfl (by omega))

theorem trace_dist_next (s : Nat→State) (hs : Trace s) (t : Nat) :
    (dist (s t)=0 → dist (s (t+1))=0 ∧ s (t+1)=cycleNext (s t)) ∧
    (0<dist (s t) → dist (s (t+1))<dist (s t)) := by
  obtain ⟨d,h,hh⟩ := hs t
  have hc := local_certificate (s t) d h
  rw [hh] at hc
  simp only [CertPred] at hc
  exact hc.2 (trace_live s hs t) (trace_live s hs (t+1))

theorem trace_dist_bound (s : Nat→State) (hs : Trace s) :
    ∀ t, dist (s t)≤7-t := by
  intro t
  induction t with
  | zero => exact (rank_bound (s 0)).2 (trace_live s hs 0)
  | succ t ih =>
    have hc := trace_dist_next s hs t
    by_cases hz : dist (s t)=0
    · have h := (hc.1 hz).1
      omega
    · have h := hc.2 (by omega)
      omega

/-- Every infinite necessary exterior trace reaches the sole four-phase
    cycle within seven macros. The actual full-ray existence is separate. -/
theorem eventual_cycle (s : Nat→State) (hs : Trace s) :
    ∀ t, 7≤t →
      (s t=13∨s t=64∨s t=57∨s t=43) ∧ s (t+1)=cycleNext (s t) := by
  intro t ht
  have hb := trace_dist_bound s hs t
  have hz : dist (s t)=0 := by omega
  exact ⟨(cycle_codes (s t)).mp hz, ((trace_dist_next s hs t).1 hz).2⟩

theorem specific_head56_dead (s : Nat→State) (hs : Trace s) (t : Nat) :
    s t≠66 := by
  intro he
  have h := trace_live s hs t
  rw [he] at h
  have hn : rank (66 : State)≠7 := by decide
  exact hn h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle_forces_affine_bit :
    ∀ (s : State) (d h : Bit), dist s=0 →
      next s d h=some (cycleNext s) →
      d.val=if s=13 ∨ s=64 then 0 else 1 := by decide

theorem cycle_digits :
    digits 13=(1,1,1,1) ∧ digits 64=(5,5,4,4) ∧
    digits 57=(4,4,9,9) ∧ digits 43=(3,3,7,7) := by decide

#print axioms cycle_forces_affine_bit
#print axioms cycle_digits
#print axioms rank_bound
#print axioms encode_decode
#print axioms cycle_codes
#print axioms local_certificate
#print axioms trace_live
#print axioms trace_dist_next
#print axioms trace_dist_bound
#print axioms eventual_cycle
#print axioms specific_head56_dead
end ReducedRayHeadCycle
