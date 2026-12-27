import P196.Direct196Overflow.AZeroProductChoiceCompleteness

/-!
SOURCE_ONLY_UNCOMPILED.
The existing literal five-row product is reused with states ordered E,F,G,U,V.
The 60 zero-output profiles are separated into 18 even and 42 odd phases.
Every zero transition switches phase. The smallest odd centre is impossible
in the odd phase; the next even centre is impossible in either phase.
The canonical attachment is a separate consumer of this exact interface.
-/
namespace Direct196Overflow.BFiveMinimalGapParity

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Stored vectors are V,U,G,F,E; product states run E,F,G,U,V. -/
def decode (v : List Nat) : List State :=
  [⟨0,v.getD 10 0,v.getD 11 0,-1,true⟩,
   ⟨0,v.getD 8 0,v.getD 9 0,-1,true⟩,
   ⟨0,v.getD 6 0,v.getD 7 0,-1,true⟩,
   ⟨1,v.getD 3 0,v.getD 4 0,Int.ofNat (v.getD 5 0),true⟩,
   ⟨1,v.getD 0 0,v.getD 1 0,Int.ofNat (v.getD 2 0),true⟩]

def evenVectors : List (List Nat) :=
  [[0,0,8,0,1,0,1,0,1,0,1,1],[0,1,9,0,1,0,1,0,1,0,1,1],[0,1,0,1,0,1,0,1,0,0,1,1],[0,1,0,1,1,2,0,1,0,0,1,1],[1,0,7,0,1,0,1,0,1,0,1,1],[1,1,8,0,1,0,1,0,1,0,1,1],[0,0,3,1,0,9,0,1,1,0,1,1],[0,1,4,1,0,9,0,1,1,0,1,1],[1,0,2,1,0,9,0,1,1,0,1,1],[1,1,3,1,0,9,0,1,1,0,1,1],[0,0,6,0,0,7,1,1,0,0,1,1],[0,0,6,0,1,8,1,1,0,0,1,1],[0,1,7,0,0,7,1,1,0,0,1,1],[0,1,7,0,1,8,1,1,0,0,1,1],[1,0,5,0,0,7,1,1,0,0,1,1],[1,0,5,0,1,8,1,1,0,0,1,1],[1,1,6,0,0,7,1,1,0,0,1,1],[1,1,6,0,1,8,1,1,0,0,1,1]]

def oddVectors : List (List Nat) :=
  [[0,0,1,0,1,0,1,0,1,0,1,1],[0,1,2,0,1,0,1,0,1,0,1,1],[0,0,3,1,0,1,0,1,0,0,1,1],[0,0,3,1,1,2,0,1,0,0,1,1],[0,1,4,1,0,1,0,1,0,0,1,1],[0,1,4,1,1,2,0,1,0,0,1,1],[0,0,6,1,0,4,0,0,1,0,1,1],[0,0,6,1,1,5,0,0,1,0,1,1],[0,1,7,1,0,4,0,0,1,0,1,1],[0,1,7,1,1,5,0,0,1,0,1,1],[1,0,0,0,1,0,1,0,1,0,1,1],[1,1,1,0,1,0,1,0,1,0,1,1],[1,0,2,1,0,1,0,1,0,0,1,1],[1,0,2,1,1,2,0,1,0,0,1,1],[1,1,3,1,0,1,0,1,0,0,1,1],[1,1,3,1,1,2,0,1,0,0,1,1],[1,0,5,1,0,4,0,0,1,0,1,1],[1,0,5,1,1,5,0,0,1,0,1,1],[1,1,6,1,0,4,0,0,1,0,1,1],[1,1,6,1,1,5,0,0,1,0,1,1],[0,0,1,0,0,4,1,1,1,0,1,1],[0,0,1,0,1,5,1,1,1,0,1,1],[0,1,2,0,0,4,1,1,1,0,1,1],[0,1,2,0,1,5,1,1,1,0,1,1],[0,0,6,1,0,9,0,1,1,0,1,1],[0,1,7,1,0,9,0,1,1,0,1,1],[1,0,0,0,0,4,1,1,1,0,1,1],[1,0,0,0,1,5,1,1,1,0,1,1],[1,1,1,0,0,4,1,1,1,0,1,1],[1,1,1,0,1,5,1,1,1,0,1,1],[1,0,5,1,0,9,0,1,1,0,1,1],[1,1,6,1,0,9,0,1,1,0,1,1],[1,0,9,0,0,2,1,0,0,0,1,1],[1,0,9,0,1,3,1,0,0,0,1,1],[0,0,7,1,0,3,1,1,0,1,1,1],[0,0,7,1,1,4,1,1,0,1,1,1],[0,1,8,1,0,3,1,1,0,1,1,1],[0,1,8,1,1,4,1,1,0,1,1,1],[1,0,6,1,0,3,1,1,0,1,1,1],[1,0,6,1,1,4,1,1,0,1,1,1],[1,1,7,1,0,3,1,1,0,1,1,1],[1,1,7,1,1,4,1,1,0,1,1,1]]

def evenStates : List (List State) := evenVectors.map decode
def oddStates : List (List State) := oddVectors.map decode
def parityStates (n : Nat) : List (List State) :=
  if n%2=0 then evenStates else oddStates

def fiveInitial : List State :=
  [initial 0,initial 0,initial 0,initial 1,initial 1]

def advance (y : Nat) (ss : List (List State)) : List (List State) :=
  ss.flatMap fun s => (productStep s y).map Prod.snd

def firstSix : List (List State) :=
  advance 0 (advance 0 (advance 0 (advance 0
    (advance 11 (advance 11 [fiveInitial])))))

/-- Before the odd V centre, one more five-row column has final output11.
All centre constraints are retained on that same column and its states. -/
def oddCentreEntry (s : List State) (z : List Nat × List State) : Bool :=
  let oldV := s.getD 4 (initial 1)
  let nextV := z.2.getD 4 (initial 1)
  let nextU := z.2.getD 3 (initial 1)
  decide (Terminal oldV (some (z.1.getD 4 0))) &&
    z.2.length == 5 && nextV.high == oldV.low &&
    nextU.low == nextU.high &&
    centreCascade (z.2.take 3).reverse (2*nextU.delay.toNat) == some 0

def oddCentreTest (s : List State) : Bool :=
  (productStep s 11).any (oddCentreEntry s)

/-- V has even width; U has its own odd centre and G,F,E have even width. -/
def evenCentreEntry (s : List State) (z : List Nat × List State) : Bool :=
  let oldV := s.getD 4 (initial 1)
  let oldU := s.getD 3 (initial 1)
  let uCentre := 2*oldV.delay.toNat
  let lastG := (uCentre+oldU.low)%10+oldU.delay.toNat
  z.1.getD 2 0 == lastG &&
    z.2.length == 3 && z.2.all (fun t => t.low == t.high)

def evenCentreTest (s : List State) : Bool :=
  let oldV := s.getD 4 (initial 1)
  let oldU := s.getD 3 (initial 1)
  decide (Terminal oldV none ∧
    Terminal oldU (some (2*oldV.delay.toNat))) &&
  [0,11].any (fun y =>
    (productStep (s.take 3) y).any (evenCentreEntry s))

def startCheck : Bool :=
  firstSix.all (fun s => decide (s∈evenStates))
def evenZeroCheck : Bool :=
  evenStates.all fun s =>
    (productStep s 0).all (fun z => decide (z.2∈oddStates))
def oddZeroCheck : Bool :=
  oddStates.all fun s =>
    (productStep s 0).all (fun z => decide (z.2∈evenStates))
def oddBoundaryCheck : Bool :=
  oddStates.all fun s =>
    (productStep s 11).all (fun z => decide (oddCentreTest z.2=false))
def evenBoundaryCheck : Bool :=
  (evenStates++oddStates).all fun s =>
    (productStep s 11).all fun z =>
      (productStep z.2 11).all (fun w => decide (evenCentreTest w.2=false))

theorem finite_start_included : startCheck=true := by decide

theorem finite_zero_parity_closed :
    evenZeroCheck=true ∧ oddZeroCheck=true := by
  constructor <;> decide

theorem finite_boundary_checks :
    oddBoundaryCheck=true ∧ evenBoundaryCheck=true := by
  constructor <;> decide

private theorem start_mem (s : List State) (h : s∈firstSix) :
    s∈evenStates := by
  have checked : ∀ x, x∈firstSix → x∈evenStates := by
    simpa only [startCheck,List.all_eq_true,decide_eq_true_eq] using
      finite_start_included
  exact checked s h

private theorem even_zero_mem
    (s : List State) (z : List Nat × List State)
    (hs : s∈evenStates) (hz : z∈productStep s 0) :
    z.2∈oddStates := by
  have checked : ∀ x, x∈evenStates →
      ∀ w, w∈productStep x 0 → w.2∈oddStates := by
    simpa only [evenZeroCheck,List.all_eq_true,decide_eq_true_eq] using
      finite_zero_parity_closed.1
  exact checked s hs z hz

private theorem odd_zero_mem
    (s : List State) (z : List Nat × List State)
    (hs : s∈oddStates) (hz : z∈productStep s 0) :
    z.2∈evenStates := by
  have checked : ∀ x, x∈oddStates →
      ∀ w, w∈productStep x 0 → w.2∈evenStates := by
    simpa only [oddZeroCheck,List.all_eq_true,decide_eq_true_eq] using
      finite_zero_parity_closed.2
  exact checked s hs z hz

/-- n counts the zero outputs after the first four zero outputs. -/
inductive ZeroReach : Nat → List State → Prop
  | start (s : List State) (h : s∈firstSix) : ZeroReach 0 s
  | advance {n : Nat} {s : List State} (h : ZeroReach n s)
      (z : List Nat × List State) (hz : z∈productStep s 0) :
      ZeroReach (n+1) z.2

/-- The finite parity invariant covers every number of zero columns. -/
theorem zero_reach_parity
    (n : Nat) (s : List State) (h : ZeroReach n s) :
    s∈parityStates n := by
  induction h with
  | start s hs => simpa [parityStates] using start_mem s hs
  | @advance n s _h z hz ih =>
      by_cases hp : n%2=0
      · have hs : s∈evenStates := by simpa [parityStates,hp] using ih
        have hn : (n+1)%2≠0 := by omega
        simpa [parityStates,hn] using even_zero_mem s z hs hz
      · have hs : s∈oddStates := by simpa [parityStates,hp] using ih
        have hn : (n+1)%2=0 := by omega
        simpa [parityStates,hn] using odd_zero_mem s z hs hz

/-- An actual smallest odd-centre attachment must have even m=4+n. -/
theorem smallest_odd_centre_requires_even
    (n : Nat) (s : List State) (z : List Nat × List State)
    (hr : ZeroReach n s) (hz : z∈productStep s 11)
    (hc : oddCentreTest z.2=true) : n%2=0 := by
  by_cases hp : n%2=0
  · exact hp
  · have hs : s∈oddStates := by
      simpa [parityStates,hp] using zero_reach_parity n s hr
    have checked : ∀ x, x∈oddStates →
        ∀ w, w∈productStep x 11 → oddCentreTest w.2=false := by
      simpa only [oddBoundaryCheck,List.all_eq_true,decide_eq_true_eq] using
        finite_boundary_checks.1
    have rejected := checked s hs z hz
    rw [rejected] at hc
    contradiction

/-- The next even-width centre is impossible for either zero-run parity. -/
theorem smallest_even_centre_impossible
    (n : Nat) (s : List State) (z w : List Nat × List State)
    (hr : ZeroReach n s) (hz : z∈productStep s 11)
    (hw : w∈productStep z.2 11) (hc : evenCentreTest w.2=true) :
    False := by
  have hs : s∈evenStates++oddStates := by
    have member := zero_reach_parity n s hr
    by_cases hp : n%2=0
    · have he : s∈evenStates := by simpa [parityStates,hp] using member
      exact List.mem_append.mpr (Or.inl he)
    · have ho : s∈oddStates := by simpa [parityStates,hp] using member
      exact List.mem_append.mpr (Or.inr ho)
  have checked : ∀ x, x∈evenStates++oddStates →
      ∀ a, a∈productStep x 11 →
      ∀ b, b∈productStep a.2 11 → evenCentreTest b.2=false := by
    simpa only [evenBoundaryCheck,List.all_eq_true,decide_eq_true_eq] using
      finite_boundary_checks.2
  have rejected := checked s hs z hz w hw
  rw [rejected] at hc
  contradiction

#print axioms finite_start_included
#print axioms finite_zero_parity_closed
#print axioms finite_boundary_checks
#print axioms zero_reach_parity
#print axioms smallest_odd_centre_requires_even
#print axioms smallest_even_centre_impossible

end Direct196Overflow.BFiveMinimalGapParity
