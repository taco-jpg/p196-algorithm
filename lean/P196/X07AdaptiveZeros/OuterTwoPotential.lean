import Lean

/-! A finite two-column potential for the established physical prefix
projection. The table was found by shortest-path computation; every edge
inequality below is checked in the Lean kernel. No search result is trusted. -/
namespace X07AdaptiveZeros
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def outerTwoCarry (a b e : Nat) : Nat := (a+(b+e)/10)/10

def outerTwoNext (a b e : Nat) : Nat×Nat :=
  if outerTwoCarry a b e=0 then
    (a%10+(a+(b+e)/10)%10,(b+a/10)%10+(b+e)%10)
  else (a%10+1,(b+a/10)%10+(a+(b+e)/10)%10)

private def outerTwoTable : List (List Nat) := [
  [18,12,15,15,15,18,18,15,14,14,15,14,15,13,13,16,16,13,13],
  [11,11,11,9,14,12,12,14,14,14,14,17,17,17,14,13,13,13,13],
  [13,14,13,11,14,9,12,10,12,11,15,12,15,12,11,12,10,12,12],
  [9,10,10,10,10,8,6,8,6,13,11,11,11,11,13,10,10,13,10],
  [13,13,16,13,16,13,16,16,12,13,9,12,12,12,12,12,10,12,12],
  [12,10,10,13,11,12,10,10,13,13,8,6,11,9,9,6,6,11,9],
  [14,14,11,10,14,14,11,10,10,10,8,11,6,9,10,11,11,9,7],
  [8,8,9,8,9,8,9,7,9,9,7,5,3,5,7,7,3,5,5],
  [10,7,10,10,10,7,7,10,7,12,6,9,9,9,12,12,9,8,8],
  [9,12,12,12,15,15,12,11,11,15,12,12,12,15,15,12,11,11,12],
  [8,6,11,9,9,11,11,11,11,8,6,11,9,9,11,11,11,11,14],
  [8,11,6,9,7,9,8,12,9,10,11,6,9,7,9,8,12,9,12],
  [7,5,3,5,3,10,8,8,8,7,5,3,5,3,10,8,8,8,8],
  [10,13,13,9,10,6,9,9,9,13,13,13,9,10,6,9,9,9,9],
  [7,7,10,10,5,3,8,6,6,9,7,10,10,5,3,8,6,6,3],
  [7,7,7,5,8,3,6,7,8,8,7,7,5,8,3,6,7,8,8],
  [6,6,4,2,0,2,4,4,0,6,6,4,2,0,2,4,4,0,2],
  [9,3,6,6,6,9,9,6,5,9,3,6,6,6,9,9,6,5,5]
]

def outerTwoPotential (a b : Nat) : Nat :=
  ((outerTwoTable.getD (a-1) []).getD b 0)

private theorem outer_two_finite :
    ∀ a ∈ List.range 19, ∀ b ∈ List.range 19, ∀ e ∈ [0,1], 0<a →
      outerTwoPotential (outerTwoNext a b e).1 (outerTwoNext a b e).2+1≤
        outerTwoPotential a b+4*outerTwoCarry a b e := by decide

theorem outer_two_potential_step (a b e : Nat)
    (ha : 0<a) (ha18 : a≤18) (hb : b≤18) (he : e≤1) :
    outerTwoPotential (outerTwoNext a b e).1 (outerTwoNext a b e).2+1≤
      outerTwoPotential a b+4*outerTwoCarry a b e := by
  exact outer_two_finite a (by simp; omega) b (by simp; omega)
    e (by simp; omega) ha

theorem outer_two_potential_endpoints :
    outerTwoPotential 8 10=7 ∧ outerTwoPotential 1 0=18 := by decide

/-- A concrete path proves optimality of the endpoint gain for this exact
two-column relaxation and this unit-time/four-overflow inequality.
The path is not asserted to have an ordinary decimal realization. -/
theorem outer_two_endpoint_gap_bound (H : Nat → Nat → Int)
    (hb : ∀ a b e, 0<a → a≤18 → b≤18 → e≤1 →
      H (outerTwoNext a b e).1 (outerTwoNext a b e).2+1≤
        H a b+4*(outerTwoCarry a b e:Int)) :
    H 1 0≤H 8 10+11 := by
  have h0 := hb 8 10 0 (by decide) (by decide) (by decide) (by decide)
  change H 17 0+1≤H 8 10+0 at h0
  have h1 := hb 17 0 0 (by decide) (by decide) (by decide) (by decide)
  change H 8 8+1≤H 17 0+4 at h1
  have h2 := hb 8 8 1 (by decide) (by decide) (by decide) (by decide)
  change H 16 17+1≤H 8 8+0 at h2
  have h3 := hb 16 17 0 (by decide) (by decide) (by decide) (by decide)
  change H 7 15+1≤H 16 17+4 at h3
  have h4 := hb 7 15 1 (by decide) (by decide) (by decide) (by decide)
  change H 15 11+1≤H 7 15+0 at h4
  have h5 := hb 15 11 0 (by decide) (by decide) (by decide) (by decide)
  change H 6 8+1≤H 15 11+4 at h5
  have h6 := hb 6 8 0 (by decide) (by decide) (by decide) (by decide)
  change H 12 16+1≤H 6 8+0 at h6
  have h7 := hb 12 16 0 (by decide) (by decide) (by decide) (by decide)
  change H 3 10+1≤H 12 16+4 at h7
  have h8 := hb 3 10 0 (by decide) (by decide) (by decide) (by decide)
  change H 7 0+1≤H 3 10+0 at h8
  have h9 := hb 7 0 1 (by decide) (by decide) (by decide) (by decide)
  change H 14 1+1≤H 7 0+0 at h9
  have h10 := hb 14 1 0 (by decide) (by decide) (by decide) (by decide)
  change H 5 6+1≤H 14 1+4 at h10
  have h11 := hb 5 6 1 (by decide) (by decide) (by decide) (by decide)
  change H 10 13+1≤H 5 6+0 at h11
  have h12 := hb 10 13 0 (by decide) (by decide) (by decide) (by decide)
  change H 1 5+1≤H 10 13+4 at h12
  have h13 := hb 1 5 1 (by decide) (by decide) (by decide) (by decide)
  change H 2 11+1≤H 1 5+0 at h13
  have h14 := hb 2 11 0 (by decide) (by decide) (by decide) (by decide)
  change H 5 2+1≤H 2 11+0 at h14
  have h15 := hb 5 2 1 (by decide) (by decide) (by decide) (by decide)
  change H 10 5+1≤H 5 2+0 at h15
  have h16 := hb 10 5 0 (by decide) (by decide) (by decide) (by decide)
  change H 1 6+1≤H 10 5+4 at h16
  have h17 := hb 1 6 0 (by decide) (by decide) (by decide) (by decide)
  change H 2 12+1≤H 1 6+0 at h17
  have h18 := hb 2 12 0 (by decide) (by decide) (by decide) (by decide)
  change H 5 4+1≤H 2 12+0 at h18
  have h19 := hb 5 4 1 (by decide) (by decide) (by decide) (by decide)
  change H 10 9+1≤H 5 4+0 at h19
  have h20 := hb 10 9 0 (by decide) (by decide) (by decide) (by decide)
  change H 1 0+1≤H 10 9+4 at h20
  omega

#print axioms outer_two_potential_step
#print axioms outer_two_potential_endpoints
#print axioms outer_two_endpoint_gap_bound
end X07AdaptiveZeros
