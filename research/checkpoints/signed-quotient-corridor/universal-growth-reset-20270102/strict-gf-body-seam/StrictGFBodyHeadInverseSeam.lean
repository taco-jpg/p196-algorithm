import StrictGFBodyTwoColumnSeam
namespace StrictGFBodyHeadInverseSeam
open StrictGFBodyTwoColumnSeam
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

/-- Body begins immediately after a 3-column exterior. Only the actual
    head 17→8→17 is fixed; both other raw columns are allowed to vary
    without temporal period assumptions. The body fixes q2 backwards. -/
def localHead (j t : Nat) (q1 h1 h2 v2 : Int) : List Edge :=
  let B1 := q1+h2-10*h1
  let r1 := (q1+1)%10+7+h1
  let C1 := r1+v2-10
  let l2 := (q1+1)/10
  let lf2 := r1/10
  let q2 := bulkGZ t j-bulkGH t j+10*h2
  let r2 := (q2+l2)%10+B1
  let C2 := r2+bulkFH t j-10*v2
  if digit B1 ∧ digit C1 ∧ raw q2 ∧
      (q2+l2)/10=bulkGL t j ∧ digit C2 ∧
      (r2+lf2)/10=bulkFL t j
  then [((q1,q2),(r1%10+C1,(r2+lf2)%10+C2))]
  else []

def headEdges (j t : Nat) : List Edge :=
  (List.range 19).flatMap fun q =>
    ([0,1] : List Int).flatMap fun h1 =>
      ([0,1] : List Int).flatMap fun h2 =>
        ([0,1] : List Int).flatMap fun v2 =>
          localHead j t (Int.ofNat q) h1 h2 v2

def headCompat (j : Nat) : Bool :=
  (headEdges j 0).any fun a =>
    (headEdges j 1).any fun b => a.2==b.1

/-- Every spatial offset fails the same phase0→1 seam. -/
theorem first_adjacency_empty : ∀ j : Fin 4, headCompat j.val=false := by decide

theorem no_two (j : Fin 4) (a b c : DigPair)
    (ha : (a,b) ∈ headEdges j.val 0)
    (hb : (b,c) ∈ headEdges j.val 1) : False := by
  have h : headCompat j.val=true := by
    unfold headCompat
    apply List.any_eq_true.mpr
    refine ⟨(a,b),ha,?_⟩
    apply List.any_eq_true.mpr
    exact ⟨(b,c),hb,by simp⟩
  simp [first_adjacency_empty j] at h

#print axioms first_adjacency_empty
#print axioms no_two
end StrictGFBodyHeadInverseSeam
