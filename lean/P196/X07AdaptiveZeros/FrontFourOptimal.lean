import P196.X07AdaptiveZeros.FrontFourCycle

/-! A different eleven-edge cycle survives the fourth retained coefficient.
The named22-edge obstruction therefore does not improve the optimal3/7
coefficient of the full four-cell relaxation. No ordinary-orbit realization
or phase16 reachability is asserted by this finite cycle certificate. -/
namespace X07AdaptiveZeros.FrontFourOptimal
open FrontFourCycle

def states : List (Nat×Nat×Nat×Nat×Nat) := [(1,2,11,18,9),(2,5,3,17,9),(5,10,7,14,9),(11,1,0,16,9),(2,1,1,7,7),(5,2,2,14,14),(10,4,5,9,9),(1,4,9,15,9),(2,9,9,10,9),(5,1,9,9,0),(10,2,18,18,0)]
def controls : List (Nat×Nat) := [(0,0),(1,0),(1,1),(0,1),(1,0),(0,0),(0,1),(0,0),(1,0),(0,0),(0,0)]
def erosions : List Nat := [0,0,2,1,0,0,1,0,2,0,1]
def growths : List Nat := [0,0,0,1,0,0,1,0,0,0,1]
def stateAt (i : Nat) := states.getD (i%11) (1,0,0,0,0)
def controlAt (i : Nat) := controls.getD (i%11) (0,0)
def erosionAt (i : Nat) := erosions.getD (i%11) 0
def growthAt (i : Nat) := growths.getD (i%11) 0

theorem critical_four_domains : ∀ i : Fin 11,
    let s := stateAt i.val
    let u := controlAt i.val
    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2.1≤18 ∧ s.2.2.2.1≤18 ∧
      s.2.2.2.2≤18 ∧ u.1≤1 ∧ u.2≤1 := by decide

theorem critical_four_edges : ∀ i : Fin 11,
    let s := stateAt i.val
    let u := controlAt i.val
    let t := stateAt (i.val+1)
    let g := frontPairOuterCarry s.1 u.1
    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧
      frontFourStep g s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 u.2=
        (t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2) ∧
      frontPairErosion g s.2.1 s.2.2.1
        ((s.2.2.2.1+(s.2.2.2.2+u.2)/10)/10)=erosionAt i.val := by decide

theorem critical_four_totals :
    states.length=11 ∧ controls.length=11 ∧ erosions.sum=7 ∧ growths.sum=3 := by decide

theorem four_potential_rate_lower_bound (weight allowance : Int)
    (H : Nat→Nat→Nat→Nat→Nat→Int)
    (hb : ∀ a p f t v d u : Nat, 0<a → a≤18 → p≤18 → f≤18 → t≤18 → v≤18 → d≤1 → u≤1 →
      let g := frontPairOuterCarry a d
      let z := frontFourStep g p f t v u
      weight*(frontPairErosion g p f ((t+(v+u)/10)/10) : Int)+
        H (frontPairOuterNext a d) z.1 z.2.1 z.2.2.1 z.2.2.2≤
          H a p f t v+allowance*(g : Int)) :
    7*weight≤3*allowance := by
  have h0 := hb 1 2 11 18 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 2 5 3 17 9≤H 1 2 11 18 9+allowance*0 at h0
  have h1 := hb 2 5 3 17 9 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 10 7 14 9≤H 2 5 3 17 9+allowance*0 at h1
  have h2 := hb 5 10 7 14 9 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 11 1 0 16 9≤H 5 10 7 14 9+allowance*0 at h2
  have h3 := hb 11 1 0 16 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 2 1 1 7 7≤H 11 1 0 16 9+allowance*1 at h3
  have h4 := hb 2 1 1 7 7 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 5 2 2 14 14≤H 2 1 1 7 7+allowance*0 at h4
  have h5 := hb 5 2 2 14 14 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 10 4 5 9 9≤H 5 2 2 14 14+allowance*0 at h5
  have h6 := hb 10 4 5 9 9 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 4 9 15 9≤H 10 4 5 9 9+allowance*1 at h6
  have h7 := hb 1 4 9 15 9 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 2 9 9 10 9≤H 1 4 9 15 9+allowance*0 at h7
  have h8 := hb 2 9 9 10 9 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*2+H 5 1 9 9 0≤H 2 9 9 10 9+allowance*0 at h8
  have h9 := hb 5 1 9 9 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*0+H 10 2 18 18 0≤H 5 1 9 9 0+allowance*0 at h9
  have h10 := hb 10 2 18 18 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change weight*1+H 1 2 11 18 9≤H 10 2 18 18 0+allowance*1 at h10
  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  omega

#print axioms critical_four_domains
#print axioms critical_four_edges
#print axioms critical_four_totals
#print axioms four_potential_rate_lower_bound
end X07AdaptiveZeros.FrontFourOptimal
