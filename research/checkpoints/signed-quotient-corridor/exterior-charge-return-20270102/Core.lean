import Lean

/- Uncompiled finite cap-graph certificate draft. The original digit bridge
   and prefix projection are proved on paper in README; not kernel checked. -/
namespace ExteriorChargeReturn

def scan : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | x :: xs, c =>
    let r := scan xs ((x+c)/10)
    ((x+c)%10 :: r.1, r.2)

def adjacentLE (b : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: c :: xs => decide (a+c ≤ b) && adjacentLE b (c :: xs)

def next (q : List Nat) (h : Nat) : Option (List Nat) :=
  let lo := (scan q 0).1
  let r := scan q.reverse h
  let hi := (if r.2 = 0 then r.1.reverse else 1 :: r.1.reverse).take q.length
  if adjacentLE 9 lo && adjacentLE 9 hi then
    some (List.zipWith (· + ·) lo hi)
  else none

def successors (q : List Nat) : List (List Nat) :=
  [0,1].filterMap (next q)

def survives : Nat → List Nat → Bool
  | 0, _ => true
  | t+1, q => (successors q).any (survives t)

def extend (qs : List (List Nat)) : List (List Nat) :=
  qs.flatMap fun q =>
    (List.range 19).filterMap fun a =>
      if adjacentLE 18 (q ++ [a]) then some (q ++ [a]) else none

def profiles : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => (List.range 18).map fun a => [a+1]
  | k+2 => extend (profiles (k+1))

def threeCandidates : List (List Nat) :=
  [[1,5,0],[1,5,1],[1,10,4],[1,10,5],
   [2,10,0],[2,10,1],[2,10,3],[5,2,0]]

def fourCandidates : List (List Nat) :=
  [[1,10,4,10],[1,10,4,11]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem threeTable :
    (profiles 3).filter (survives 8) = threeCandidates := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourTable :
    (extend threeCandidates).filter (survives 8) = fourCandidates := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveTable :
    (extend fourCandidates).filter (survives 8) = [] := by
  decide

theorem localCorrectionZero (a k prev h : Int)
    (he : h = a + k - prev) (hk : k = 0) (hp : prev = 0) : h = a := by
  omega

theorem capSumBound (a b c d : Nat)
    (h1 : a+b ≤ 9) (h2 : c+d ≤ 9) : (a+c)+(b+d) ≤ 18 := by
  omega

end ExteriorChargeReturn
