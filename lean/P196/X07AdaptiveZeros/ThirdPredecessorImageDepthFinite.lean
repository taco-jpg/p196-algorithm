import P196.Agent104P620Witness.PrefixInverse

/-! Exact finite-depth obstruction in the established prefix semantics.
The successive inverse layers have sizes 8,5,6,5,2,0. Their emptiness
excludes every physical realization; no inverse relation is redefined. -/
namespace X07AdaptiveZeros.ThirdImageDepth
open SevenColumn

def inverseLayer : Nat → List (List Nat)
  | 0 => [[18,0,9,0,9],[18,0,9,0,18],[18,0,18,0,9],[18,0,18,0,18],[18,0,18,9,18],[18,9,18,0,9],[18,9,18,0,18],[18,9,18,9,18]]
  | 1 => [[9,0,4,10,4],[9,0,4,10,9],[9,0,4,10,8],[9,0,9,0,4],[9,0,9,0,9]]
  | 2 => [[4,10,1,15,1],[4,10,1,15,4],[4,10,1,15,9],[4,10,1,15,3],[4,10,4,0,2],[4,10,4,0,4]]
  | 3 => [[2,5,0,17,10],[2,5,0,17,11],[2,5,0,17,14],[2,5,2,0,1],[2,5,2,0,2]]
  | 4 => [[1,2,10,8,5],[1,2,10,8,7]]
  | 5 => []
  | _ => []

private theorem inverse_initial_finite :
    ∀ p ∈ prefixPredecessors [9,9,9,9,9],
      p.headD 0=18 → p∈inverseLayer 0 := by decide

private theorem inverse_layer_finite :
    ∀ i ∈ List.range 5, ∀ p∈inverseLayer i,
      ∀ r∈prefixPredecessors p, r∈inverseLayer (i+1) := by decide

theorem image_depth_initial (p : List Nat)
    (hp : p∈prefixPredecessors [9,9,9,9,9]) (ho : p.headD 0=18) :
    p∈inverseLayer 0 :=
  inverse_initial_finite p hp ho

theorem image_depth_predecessor (i : Nat) (p r : List Nat)
    (hi : i<5) (hp : p∈inverseLayer i) (hr : r∈prefixPredecessors p) :
    r∈inverseLayer (i+1) :=
  inverse_layer_finite i (by simpa only [List.mem_range] using hi) p hp r hr

/-- No five-step prefix history precedes an eighteen-outer immediate
predecessor of the five-nine prefix. -/
theorem no_five_prefix_preimages (p0 p1 p2 p3 p4 p5 : List Nat)
    (h5 : p5∈prefixPredecessors [9,9,9,9,9]) (ho : p5.headD 0=18)
    (h4 : p4∈prefixPredecessors p5) (h3 : p3∈prefixPredecessors p4)
    (h2 : p2∈prefixPredecessors p3) (h1 : p1∈prefixPredecessors p2)
    (h0 : p0∈prefixPredecessors p1) : False := by
  have k5 := image_depth_initial p5 h5 ho
  have k4 := image_depth_predecessor 0 p5 p4 (by decide) k5 h4
  have k3 := image_depth_predecessor 1 p4 p3 (by decide) k4 h3
  have k2 := image_depth_predecessor 2 p3 p2 (by decide) k3 h2
  have k1 := image_depth_predecessor 3 p2 p1 (by decide) k2 h1
  have k0 := image_depth_predecessor 4 p1 p0 (by decide) k1 h0
  exact List.not_mem_nil k0

#print axioms image_depth_initial
#print axioms image_depth_predecessor
#print axioms no_five_prefix_preimages
end X07AdaptiveZeros.ThirdImageDepth

