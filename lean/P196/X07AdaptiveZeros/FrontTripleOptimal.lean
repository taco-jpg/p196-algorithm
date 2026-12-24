import P196.X07AdaptiveZeros.FrontTripleModel
import P196.X07AdaptiveZeros.FrontPairJoint

/-! Matching exact cycle for the three-cell finite relaxation.
The 22 edges have erosion14 and growth6. No ordinary realization
or initial reachability is asserted by this finite certificate. -/
namespace X07AdaptiveZeros.FrontTripleOptimal

def states : List (Nat×Nat×Nat×Nat) := [(1,9,18,18),(2,1,9,17),(5,3,9,14),(10,7,9,8),(1,7,16,17),(2,15,13,15),(5,1,11,8),(10,3,2,17),(1,3,5,10),(2,6,11,0),(5,13,2,1),(11,1,6,5),(2,1,7,11),(5,2,15,2),(11,5,10,5),(2,5,6,6),(5,10,12,12),(10,1,1,6),(1,1,2,7),(2,2,4,14),(5,4,9,9),(10,9,9,9)]
def controls : List (Nat×Nat) := [(0,0),(1,0),(0,0),(0,0),(0,0),(1,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(1,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,0),(1,1),(0,1),(0,0)]
def erosions : List Nat := [2,0,0,1,0,2,0,1,0,0,2,1,0,0,1,0,2,1,0,0,0,1]
def growths : List Nat := [0,0,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,0,0,1]
def stateAt (i : Nat) := states.getD (i%22) (1,0,0,0)
def controlAt (i : Nat) := controls.getD (i%22) (0,0)
def erosionAt (i : Nat) := erosions.getD (i%22) 0
def growthAt (i : Nat) := growths.getD (i%22) 0

theorem critical_triple_domains : ∀ i : Fin 22,
    let s := stateAt i.val
    let u := controlAt i.val
    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2.1≤18 ∧ s.2.2.2≤18 ∧
      u.1≤1 ∧ u.2≤1 := by decide

theorem critical_triple_edges : ∀ i : Fin 22,
    let s := stateAt i.val
    let u := controlAt i.val
    let t := stateAt (i.val+1)
    let g := frontPairOuterCarry s.1 u.1
    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧
      frontTripleStep g s.2.1 s.2.2.1 s.2.2.2 u.2=
        (t.2.1,t.2.2.1,t.2.2.2) ∧
      frontPairErosion g s.2.1 s.2.2.1 ((s.2.2.2+u.2)/10)=erosionAt i.val := by decide

theorem critical_triple_totals :
    states.length=22 ∧ controls.length=22 ∧ erosions.sum=14 ∧ growths.sum=6 := by decide

theorem triple_potential_rate_lower_bound (weight allowance : Int)
    (H : Nat→Nat→Nat→Nat→Int)
    (hb : ∀ a p f t d u : Nat, 0<a → a≤18 → p≤18 → f≤18 → t≤18 → d≤1 → u≤1 →
      let g := frontPairOuterCarry a d
      let v := frontTripleStep g p f t u
      weight*(frontPairErosion g p f ((t+u)/10) : Int)+
        H (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤H a p f t+allowance*(g : Int)) :
    7*weight≤3*allowance := by
  have h0 := hb 1 9 18 18 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 2 1 9 17≤H 1 9 18 18+allowance*0 at h0
  have h1 := hb 2 1 9 17 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 3 9 14≤H 2 1 9 17+allowance*0 at h1
  have h2 := hb 5 3 9 14 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 10 7 9 8≤H 5 3 9 14+allowance*0 at h2
  have h3 := hb 10 7 9 8 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 7 16 17≤H 10 7 9 8+allowance*1 at h3
  have h4 := hb 1 7 16 17 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 2 15 13 15≤H 1 7 16 17+allowance*0 at h4
  have h5 := hb 2 15 13 15 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 5 1 11 8≤H 2 15 13 15+allowance*0 at h5
  have h6 := hb 5 1 11 8 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 10 3 2 17≤H 5 1 11 8+allowance*0 at h6
  have h7 := hb 10 3 2 17 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 3 5 10≤H 10 3 2 17+allowance*1 at h7
  have h8 := hb 1 3 5 10 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 2 6 11 0≤H 1 3 5 10+allowance*0 at h8
  have h9 := hb 2 6 11 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 13 2 1≤H 2 6 11 0+allowance*0 at h9
  have h10 := hb 5 13 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 11 1 6 5≤H 5 13 2 1+allowance*0 at h10
  have h11 := hb 11 1 6 5 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 2 1 7 11≤H 11 1 6 5+allowance*1 at h11
  have h12 := hb 2 1 7 11 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 2 15 2≤H 2 1 7 11+allowance*0 at h12
  have h13 := hb 5 2 15 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 11 5 10 5≤H 5 2 15 2+allowance*0 at h13
  have h14 := hb 11 5 10 5 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 2 5 6 6≤H 11 5 10 5+allowance*1 at h14
  have h15 := hb 2 5 6 6 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 10 12 12≤H 2 5 6 6+allowance*0 at h15
  have h16 := hb 5 10 12 12 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 10 1 1 6≤H 5 10 12 12+allowance*0 at h16
  have h17 := hb 10 1 1 6 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 1 2 7≤H 10 1 1 6+allowance*1 at h17
  have h18 := hb 1 1 2 7 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 2 2 4 14≤H 1 1 2 7+allowance*0 at h18
  have h19 := hb 2 2 4 14 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 4 9 9≤H 2 2 4 14+allowance*0 at h19
  have h20 := hb 5 4 9 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 10 9 9 9≤H 5 4 9 9+allowance*0 at h20
  have h21 := hb 10 9 9 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 9 18 18≤H 10 9 9 9+allowance*1 at h21
  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
  omega

#print axioms critical_triple_domains
#print axioms critical_triple_edges
#print axioms critical_triple_totals
#print axioms triple_potential_rate_lower_bound
end X07AdaptiveZeros.FrontTripleOptimal
