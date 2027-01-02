import Lean
set_option warningAsError true

/- Independent strict Lean 4.19 replay of the author's local graph core.
   Mathematical statements and proofs unchanged. Physical width/center embedding
   and enumeration-to-count correspondence remain paper/Python in README.md.
   This is not an original-word adapter or an all-time proof. -/
namespace CommonThreeClockHit

abbrev Port := Nat × Nat
abbrev FF := Port × Port
abbrev GF := Port × Nat × Port

def ports : List Port := [(0,0),(0,1),(1,0),(1,1)]

def flatEdges (p : Port) (y : Nat) : List (Port × Nat) :=
  (List.range 19).flatMap fun x =>
    (List.range 2).filterMap fun b =>
      if (x+b)/10 = p.2 ∧ (x+p.1)%10+(x+b)%10 = y then
        some (((x+p.1)/10,b),x)
      else none

def ffEdge (s : FF) (m : Nat) : List FF :=
  (flatEdges s.2 (11*m)).flatMap fun tx =>
    (flatEdges s.1 tx.2).map fun rq => (rq.1,tx.1)

def gfEdge (s : GF) (m : Nat) : List GF :=
  (flatEdges s.2.2 (11*m)).flatMap fun tx =>
    (List.range 19).flatMap fun q =>
      (List.range 2).filterMap fun b =>
        if (q+b)/10 = s.1.2 ∧ (q+s.1.1)%10+s.2.1 = tx.2 then
          some (((q+s.1.1)/10,b),(q+b)%10,tx.1)
        else none

def allFF : List FF := ports.flatMap fun p => ports.map fun z => (p,z)
def allGF : List GF :=
  ports.flatMap fun p => (List.range 10).flatMap fun h =>
    ports.map fun z => (p,h,z)

def forbidden : List Nat := [0,0,1,1,0,1,1,0,0,1,0]

def scanFF (ss : List FF) (m : Nat) : List FF :=
  (ss.flatMap fun s => ffEdge s m).eraseDups

def scanGF (ss : List GF) (m : Nat) : List GF :=
  (ss.flatMap fun s => gfEdge s m).eraseDups

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ff_forbidden : forbidden.foldl scanFF allFF = [] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gf_forbidden : forbidden.foldl scanGF allGF = [] := by decide

theorem local_normalization (q u v a b lo hi : Nat)
    (hl : lo + 10*a = q+u) (hh : hi + 10*v = q+b)
    (hlo : lo < 10) (hhi : hi < 10) :
    a = (q+u)/10 ∧ v = (q+b)/10 ∧
    lo = (q+u)%10 ∧ hi = (q+b)%10 := by
  omega

theorem growth_center_relaxation (q u v lo : Nat)
    (h : lo+10*v=q+u) (hl : lo<10) :
    (q+u)/10=v ∧ (q+u)%10=lo := by omega

-- Exact weighted integer inequalities for the enumerated block sums.
-- Enumeration-to-count correspondence remains paper/Python in this draft.
set_option maxRecDepth 100000 in
theorem weighted_bounds :
    1493631330 * 100000^13 ≤ 1000000 * 175482^13 ∧
    1129448848 * 100000^13 ≤ 754878 * 175482^13 ∧
    851456030 * 100000^13 ≤ 569840 * 175482^13 := by decide

#print axioms CommonThreeClockHit.ff_forbidden
#print axioms CommonThreeClockHit.gf_forbidden
#print axioms CommonThreeClockHit.local_normalization
#print axioms CommonThreeClockHit.growth_center_relaxation
#print axioms CommonThreeClockHit.weighted_bounds
end CommonThreeClockHit
