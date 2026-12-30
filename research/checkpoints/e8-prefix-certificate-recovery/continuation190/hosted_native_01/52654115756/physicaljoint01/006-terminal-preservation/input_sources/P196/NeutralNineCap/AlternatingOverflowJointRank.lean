import P196.NeutralNineCap.AlternatingOverflowJointStep

/-! Small ordinary-kernel certificates for the necessary joint-coordinate
transition. Only the two innermost reflected carry bits are relaxed.
No full symmetric row, returning cap, or orbit entry is asserted. -/
namespace NeutralNineCap.AlternatingOverflowJointRank
open NeutralNineCap.AlternatingOverflowJointStep
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def core (a : Nat) : Bool := a==12 || a==13 || a==14 || a==16

def live (s : Nat×Nat) : Bool :=
  (s.1==12 && s.2==0) ||
  (s.1==12 && s.2==5) ||
  (s.1==12 && s.2==6) ||
  (s.1==12 && s.2==2) ||
  (s.1==12 && s.2==9) ||
  (s.1==12 && s.2==4) ||
  (s.1==13 && s.2==5) ||
  (s.1==13 && s.2==0) ||
  (s.1==14 && s.2==7) ||
  (s.1==14 && s.2==8) ||
  (s.1==13 && s.2==4) ||
  (s.1==14 && s.2==0) ||
  (s.1==16 && s.2==9) ||
  (s.1==16 && s.2==10) ||
  (s.1==14 && s.2==1) ||
  (s.1==16 && s.2==12) ||
  (s.1==14 && s.2==2) ||
  (s.1==16 && s.2==14) ||
  (s.1==14 && s.2==3) ||
  (s.1==16 && s.2==15) ||
  (s.1==16 && s.2==16) ||
  (s.1==14 && s.2==4) ||
  (s.1==14 && s.2==5) ||
  (s.1==14 && s.2==6)

def cycle (s : Nat×Nat) : Bool :=
  (s.1==12 && s.2==9) ||
  (s.1==13 && s.2==5) ||
  (s.1==14 && s.2==8) ||
  (s.1==16 && s.2==16)

def deadRank (s : Nat×Nat) : Nat :=
  if live s then 0 else
  match s with
  | (12,1) => 5
  | (12,3) => 4
  | (12,7) => 4
  | (12,8) => 3
  | (12,10) => 3
  | (12,11) => 3
  | (12,12) => 2
  | (12,13) => 2
  | (12,14) => 3
  | (12,15) => 3
  | (12,16) => 3
  | (12,17) => 2
  | (12,18) => 2
  | (13,1) => 6
  | (13,2) => 2
  | (13,3) => 2
  | (13,6) => 2
  | (13,7) => 2
  | (13,8) => 2
  | (13,9) => 2
  | (14,9) => 5
  | (16,11) => 5
  | (16,13) => 4
  | (16,17) => 4
  | (16,18) => 3
  | _ => 1

def distance (s : Nat×Nat) : Nat :=
  match s with
  | (12,6) => 1
  | (12,5) => 2
  | (12,0) => 3
  | (12,2) => 1
  | (12,4) => 3
  | (16,14) => 4
  | (16,15) => 2
  | (14,7) => 5
  | (13,0) => 6
  | (13,4) => 6
  | (16,9) => 4
  | (16,10) => 3
  | (14,0) => 5
  | (16,12) => 1
  | (14,1) => 2
  | (14,2) => 5
  | (14,3) => 3
  | (14,4) => 5
  | (14,5) => 4
  | (14,6) => 2
  | _ => 0

def cycleNext (s : Nat×Nat) : Nat×Nat :=
  match s with
  | (12,9) => (13,5)
  | (13,5) => (14,8)
  | (14,8) => (16,16)
  | _ => (12,9)

/-- Every allowed edge outside the live set stays outside and strictly
decreases the finite rank. This is a closed finite ordinary decide proof. -/
theorem finite_dead_rank :
    ∀ (a x : Fin 19) (u v : Fin 2),
      let s := (a.val,x.val)
      let t := jointStep a.val x.val u.val v.val
      core a.val=true → core t.1=true → t.2≤18 → live s=false →
        live t=false ∧ deadRank t<deadRank s := by
  decide

/-- The live transient distance is at most six and is zero exactly on
the four-state cycle. -/
theorem finite_live_rank :
    ∀ (a x : Fin 19),
      let s := (a.val,x.val)
      live s=true → distance s≤6 ∧ (distance s=0 ↔ cycle s=true) := by
  decide

/-- Among live endpoints, a cycle source has its unique indicated
successor; every noncycle source strictly lowers the transient distance. -/
theorem finite_live_step :
    ∀ (a x : Fin 19) (u v : Fin 2),
      let s := (a.val,x.val)
      let t := jointStep a.val x.val u.val v.val
      core a.val=true → core t.1=true → t.2≤18 →
      live s=true → live t=true →
        (cycle s=true → t=cycleNext s ∧ cycle t=true) ∧
        (cycle s=false → distance t<distance s) := by
  decide

theorem finite_cycle_four :
    ∀ (a x : Fin 19),
      let s := (a.val,x.val)
      cycle s=true →
        cycleNext (cycleNext (cycleNext (cycleNext s)))=s := by
  decide

#print axioms finite_dead_rank
#print axioms finite_live_rank
#print axioms finite_live_step
#print axioms finite_cycle_four
end NeutralNineCap.AlternatingOverflowJointRank
