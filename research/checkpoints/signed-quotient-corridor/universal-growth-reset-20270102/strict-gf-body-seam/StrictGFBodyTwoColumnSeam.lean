import Std
namespace StrictGFBodyTwoColumnSeam
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

abbrev DigPair := Int × Int
abbrev Edge := DigPair × DigPair
def pick (a b c d : Int) (j : Nat) : Int :=
  match j%4 with
  | 0 => a | 1 => b | 2 => c | _ => d

/-- The specified periodic three-column exterior, column2 raw q,
    G low OUT and high OUT; F low OUT and high OUT at column3. -/
def oldQ (t : Nat) : Int := pick 0 11 17 14 t
def oldG (t : Nat) : Int := pick 0 1 1 1 t
def oldF (t : Nat) : Int := pick 0 0 1 1 t

/-- True four-cell bulk periodic carry ports and previous high emission.
    Phase is GF epoch, j is the actual first body column's tile offset. -/
def bulkGL (t j : Nat) : Int :=
  match t%4 with
  | 0 => pick 1 0 0 1 j
  | 1 => pick 1 0 0 1 j
  | 2 => pick 1 1 0 0 j
  | _ => pick 0 0 1 1 j

def bulkGH (t j : Nat) : Int :=
  match t%4 with
  | 0 => pick 0 1 1 0 j
  | 1 => pick 0 0 1 1 j
  | 2 => pick 0 0 1 1 j
  | _ => pick 0 1 1 0 j

def bulkGZ (t j : Nat) : Int :=
  match t%4 with
  | 0 => pick 9 1 0 8 j
  | 1 => pick 7 1 2 8 j
  | 2 => pick 2 9 7 0 j
  | _ => pick 5 6 4 3 j

def bulkFL (t j : Nat) : Int :=
  match t%4 with
  | 0 => pick 0 1 1 0 j
  | 1 => pick 1 1 0 0 j
  | 2 => pick 0 0 1 1 j
  | _ => pick 0 1 1 0 j

def bulkFH (t j : Nat) : Int :=
  match t%4 with
  | 0 => pick 1 1 0 0 j
  | 1 => pick 0 0 1 1 j
  | 2 => pick 0 1 1 0 j
  | _ => pick 1 0 0 1 j

def digit (a : Int) : Prop := 0≤a ∧ a≤9
def raw (a : Int) : Prop := 0≤a ∧ a≤18
instance (a : Int) : Decidable (digit a) := by unfold digit; infer_instance
instance (a : Int) : Decidable (raw a) := by unfold raw; infer_instance

/-- Two free physical columns3,4, connecting selected prefix to bulk.
    The last collar q4 is forced by the bulk delayed high digit and carry.
    h3,h4,v are the three free binary actual high carries. -/
def localEdge (rot j t : Nat) (q3 h3 h4 v : Int) : List Edge :=
  let p := (t+rot)%4
  let z3 := oldQ t + h3 - 10*oldG t
  let B3 := q3 + h4 - 10*h3
  let l4 := (q3 + oldG t)/10
  let r3 := (q3 + oldG t)%10 + z3
  let C3 := r3 + v - 10*oldF t
  let q3n := (r3 + oldF t)%10 + C3
  let lf4 := (r3+oldF t)/10
  let q4 := bulkGZ p j - bulkGH p j + 10*h4
  let r4 := (q4+l4)%10+B3
  let C4 := r4+bulkFH p j-10*v
  let q4n := (r4+lf4)%10+C4
  if digit z3 ∧ digit B3 ∧ digit C3 ∧ raw q4 ∧
      (q4+l4)/10=bulkGL p j ∧ digit C4 ∧
      (r4+lf4)/10=bulkFL p j
  then [((q3,q4),(q3n,q4n))]
  else []

def edges (rot j t : Nat) : List Edge :=
  (List.range 19).flatMap fun q =>
    ([0,1] : List Int).flatMap fun h3 =>
      ([0,1] : List Int).flatMap fun h4 =>
        ([0,1] : List Int).flatMap fun v =>
          localEdge rot j t (Int.ofNat q) h3 h4 v

def compat (rot j t : Nat) : Bool :=
  (edges rot j t).any fun a =>
    (edges rot j ((t+1)%4)).any fun b => a.2==b.1

/-- Every phase/spatial body rotation fails either transition0→1
    or transition1→2. No temporal cycle of any length can traverse. -/
theorem adjacent_empty : ∀ rot j : Fin 4,
    compat rot.val j.val 0=false ∨ compat rot.val j.val 1=false := by decide

theorem compatible_of_edges (rot j t : Nat) (a b c : DigPair)
    (ha : (a,b) ∈ edges rot j t)
    (hb : (b,c) ∈ edges rot j ((t+1)%4)) :
    compat rot j t=true := by
  unfold compat
  apply List.any_eq_true.mpr
  refine ⟨(a,b),ha,?_⟩
  apply List.any_eq_true.mpr
  exact ⟨(b,c),hb,by simp⟩

theorem no_three (rot j : Fin 4) (a b c d : DigPair)
    (h0 : (a,b) ∈ edges rot.val j.val 0)
    (h1 : (b,c) ∈ edges rot.val j.val 1)
    (h2 : (c,d) ∈ edges rot.val j.val 2) : False := by
  have c0 := compatible_of_edges rot.val j.val 0 a b c h0 h1
  have c1 := compatible_of_edges rot.val j.val 1 b c d h1 h2
  rcases adjacent_empty rot j with h | h
  · simp [h] at c0
  · simp [h] at c1

#print axioms adjacent_empty
#print axioms compatible_of_edges
#print axioms no_three
end StrictGFBodyTwoColumnSeam
