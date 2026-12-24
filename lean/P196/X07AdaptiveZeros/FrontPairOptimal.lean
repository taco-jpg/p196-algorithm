import P196.X07AdaptiveZeros.FrontPairJoint

/-! A matching27-edge cycle for the outer/two-cell frontier relaxation.
It has erosion17 and7 overflows. All interfaces use the shared pure
model. The deeper front bit and outer bit remain independent; no
ordinary decimal realization or phase16 reachability is asserted. -/
namespace X07AdaptiveZeros.FrontPairOptimal

def states : List (Nat × Nat × Nat) := [(1,1,2),(2,2,4),(5,4,9),(10,9,9),(1,9,18),(2,1,9),(5,3,9),(10,7,9),(1,7,16),(2,15,12),(5,1,11),(10,3,2),(1,3,5),(2,6,10),(5,13,0),(11,1,6),(2,1,7),(5,2,14),(10,5,9),(1,5,14),(2,11,9),(5,1,3),(10,2,7),(1,2,9),(2,5,9),(5,10,18),(10,1,1)]
def controls : List (Nat × Nat) := [(0,0),(1,1),(0,1),(0,0),(0,0),(1,1),(0,1),(0,0),(0,0),(1,0),(0,0),(0,0),(0,0),(1,0),(1,0),(0,0),(1,0),(0,1),(0,0),(0,1),(1,1),(0,1),(0,0),(0,1),(1,0),(0,0),(0,0)]
def erosions : List Nat := [0,0,0,1,2,0,0,1,0,2,0,1,0,0,2,1,0,0,1,0,2,0,1,0,0,2,1]
def growths : List Nat := [0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0,1,0,0,0,1]
def stateAt (i : Nat) : Nat × Nat × Nat := states.getD (i%27) (1,1,2)
def controlAt (i : Nat) : Nat × Nat := controls.getD (i%27) (0,0)
def erosionAt (i : Nat) : Nat := erosions.getD (i%27) 0
def growthAt (i : Nat) : Nat := growths.getD (i%27) 0

theorem critical_cycle_domains : ∀ i : Fin 27,
    let s := stateAt i.val
    let u := controlAt i.val
    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2≤18 ∧ u.1≤1 ∧ u.2≤1 := by decide

theorem critical_cycle_edges : ∀ i : Fin 27,
    let s := stateAt i.val
    let u := controlAt i.val
    let t := stateAt (i.val+1)
    let g := frontPairOuterCarry s.1 u.1
    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧
      frontPairStep g s.2.1 s.2.2 u.2=(t.2.1,t.2.2) ∧
      frontPairErosion g s.2.1 s.2.2 u.2=erosionAt i.val := by decide

theorem critical_cycle_totals :
    states.length=27 ∧ controls.length=27 ∧ erosions.sum=17 ∧ growths.sum=7 := by decide

/-- Every potential valid on all admitted two-cell edges must permit
at least17/7 erasures per overflow. This is a relaxation statement. -/
theorem width_potential_rate_lower_bound (weight allowance : Int)
    (potential : Nat → Nat → Nat → Int)
    (hbound : ∀ a p f d e : Nat, 0<a → a≤18 → p≤18 → f≤18 → d≤1 → e≤1 →
      weight*(frontPairErosion (frontPairOuterCarry a d) p f e : Int)+
        potential (frontPairOuterNext a d)
          (frontPairStep (frontPairOuterCarry a d) p f e).1
          (frontPairStep (frontPairOuterCarry a d) p f e).2 ≤
        potential a p f+allowance*(frontPairOuterCarry a d : Int)) :
    17*weight≤7*allowance := by
  have h0 := hbound 1 1 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 2 2 4≤potential 1 1 2+allowance*0 at h0
  have h1 := hbound 2 2 4 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 5 4 9≤potential 2 2 4+allowance*0 at h1
  have h2 := hbound 5 4 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 10 9 9≤potential 5 4 9+allowance*0 at h2
  have h3 := hbound 10 9 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 9 18≤potential 10 9 9+allowance*1 at h3
  have h4 := hbound 1 9 18 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+potential 2 1 9≤potential 1 9 18+allowance*0 at h4
  have h5 := hbound 2 1 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 5 3 9≤potential 2 1 9+allowance*0 at h5
  have h6 := hbound 5 3 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 10 7 9≤potential 5 3 9+allowance*0 at h6
  have h7 := hbound 10 7 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 7 16≤potential 10 7 9+allowance*1 at h7
  have h8 := hbound 1 7 16 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 2 15 12≤potential 1 7 16+allowance*0 at h8
  have h9 := hbound 2 15 12 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+potential 5 1 11≤potential 2 15 12+allowance*0 at h9
  have h10 := hbound 5 1 11 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 10 3 2≤potential 5 1 11+allowance*0 at h10
  have h11 := hbound 10 3 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 3 5≤potential 10 3 2+allowance*1 at h11
  have h12 := hbound 1 3 5 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 2 6 10≤potential 1 3 5+allowance*0 at h12
  have h13 := hbound 2 6 10 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 5 13 0≤potential 2 6 10+allowance*0 at h13
  have h14 := hbound 5 13 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+potential 11 1 6≤potential 5 13 0+allowance*0 at h14
  have h15 := hbound 11 1 6 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 2 1 7≤potential 11 1 6+allowance*1 at h15
  have h16 := hbound 2 1 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 5 2 14≤potential 2 1 7+allowance*0 at h16
  have h17 := hbound 5 2 14 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 10 5 9≤potential 5 2 14+allowance*0 at h17
  have h18 := hbound 10 5 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 5 14≤potential 10 5 9+allowance*1 at h18
  have h19 := hbound 1 5 14 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 2 11 9≤potential 1 5 14+allowance*0 at h19
  have h20 := hbound 2 11 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+potential 5 1 3≤potential 2 11 9+allowance*0 at h20
  have h21 := hbound 5 1 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 10 2 7≤potential 5 1 3+allowance*0 at h21
  have h22 := hbound 10 2 7 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 2 9≤potential 10 2 7+allowance*1 at h22
  have h23 := hbound 1 2 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 2 5 9≤potential 1 2 9+allowance*0 at h23
  have h24 := hbound 2 5 9 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+potential 5 10 18≤potential 2 5 9+allowance*0 at h24
  have h25 := hbound 5 10 18 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+potential 10 1 1≤potential 5 10 18+allowance*0 at h25
  have h26 := hbound 10 1 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+potential 1 1 2≤potential 10 1 1+allowance*1 at h26
  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  omega

theorem no_stronger_front_pair_coefficient (weight allowance : Int)
    (potential : Nat → Nat → Nat → Int) (hstrict : 7*allowance<17*weight) :
    ¬(∀ a p f d e : Nat, 0<a → a≤18 → p≤18 → f≤18 → d≤1 → e≤1 →
      weight*(frontPairErosion (frontPairOuterCarry a d) p f e : Int)+
        potential (frontPairOuterNext a d)
          (frontPairStep (frontPairOuterCarry a d) p f e).1
          (frontPairStep (frontPairOuterCarry a d) p f e).2 ≤
        potential a p f+allowance*(frontPairOuterCarry a d : Int)) := by
  intro hbound
  have hrate := width_potential_rate_lower_bound weight allowance potential hbound
  omega

#print axioms critical_cycle_domains
#print axioms critical_cycle_edges
#print axioms critical_cycle_totals
#print axioms width_potential_rate_lower_bound
#print axioms no_stronger_front_pair_coefficient
end X07AdaptiveZeros.FrontPairOptimal
