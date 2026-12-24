import P196.X07AdaptiveZeros.JointCycle

/-! Sharpness of the erosion-per-overflow relaxation. This16-edge symbolic
cycle has10 erased cells and4 overflows. Its three boundary inputs remain
independent; no ordinary decimal realization is asserted. -/
namespace X07AdaptiveZeros.JointWidthCycle
open X07AdaptiveZeros.JointCycle

def states : List State := [⟨1,1,1⟩,⟨2,2,2⟩,⟨5,4,4⟩,⟨10,9,9⟩,⟨1,9,9⟩,⟨2,1,1⟩,⟨5,2,2⟩,⟨10,4,4⟩,⟨1,4,4⟩,⟨2,9,9⟩,⟨5,1,1⟩,⟨10,2,2⟩,⟨1,2,2⟩,⟨2,4,4⟩,⟨5,9,9⟩,⟨10,1,1⟩]
def controls : List Input := [⟨false,false,false⟩,⟨true,false,false⟩,⟨false,true,true⟩,⟨false,false,false⟩,⟨false,true,true⟩,⟨true,false,false⟩,⟨false,false,false⟩,⟨false,false,false⟩,⟨false,true,true⟩,⟨true,true,true⟩,⟨false,false,false⟩,⟨false,false,false⟩,⟨false,false,false⟩,⟨true,true,true⟩,⟨false,true,true⟩,⟨false,false,false⟩]
def costs : List Nat := [0,0,0,1,2,0,0,1,0,2,0,1,0,0,2,1]
def growths : List Nat := [0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1]
def stateAt (i : Nat) : State := states.getD (i%16) ⟨1,1,1⟩
def controlAt (i : Nat) : Input := controls.getD (i%16) zeroInput
def costAt (i : Nat) : Nat := costs.getD (i%16) 0
def growthAt (i : Nat) : Nat := growths.getD (i%16) 0
def overflow (s : State) (u : Input) : Nat := (s.outer+u.outer.toNat)/10

theorem width_cycle_checked : ∀ i : Fin 16,
    Valid (stateAt i.val) ∧
    step (stateAt i.val) (controlAt i.val)=
      (stateAt (i.val+1),costAt i.val) ∧
    overflow (stateAt i.val) (controlAt i.val)=growthAt i.val := by decide

theorem width_cycle_totals : costs.sum=10 ∧ growths.sum=4 := by decide

/-- Every joint-state potential valid on all admitted edges must allow
at least5/2 erased cells per overflow. This concerns the stated relaxation. -/
theorem width_potential_rate_lower_bound (weight allowance : Int)
    (potential : State → Int)
    (hbound : ∀ s u, Valid s →
      weight*((step s u).2:Int)+potential (step s u).1≤
        potential s+allowance*(overflow s u:Int)) :
    5*weight≤2*allowance := by
  have h0 := hbound (stateAt 0) (controlAt 0) ((width_cycle_checked ⟨0,by decide⟩).1)
  change weight*0+potential (stateAt 1)≤potential (stateAt 0)+allowance*0 at h0
  have h1 := hbound (stateAt 1) (controlAt 1) ((width_cycle_checked ⟨1,by decide⟩).1)
  change weight*0+potential (stateAt 2)≤potential (stateAt 1)+allowance*0 at h1
  have h2 := hbound (stateAt 2) (controlAt 2) ((width_cycle_checked ⟨2,by decide⟩).1)
  change weight*0+potential (stateAt 3)≤potential (stateAt 2)+allowance*0 at h2
  have h3 := hbound (stateAt 3) (controlAt 3) ((width_cycle_checked ⟨3,by decide⟩).1)
  change weight*1+potential (stateAt 4)≤potential (stateAt 3)+allowance*1 at h3
  have h4 := hbound (stateAt 4) (controlAt 4) ((width_cycle_checked ⟨4,by decide⟩).1)
  change weight*2+potential (stateAt 5)≤potential (stateAt 4)+allowance*0 at h4
  have h5 := hbound (stateAt 5) (controlAt 5) ((width_cycle_checked ⟨5,by decide⟩).1)
  change weight*0+potential (stateAt 6)≤potential (stateAt 5)+allowance*0 at h5
  have h6 := hbound (stateAt 6) (controlAt 6) ((width_cycle_checked ⟨6,by decide⟩).1)
  change weight*0+potential (stateAt 7)≤potential (stateAt 6)+allowance*0 at h6
  have h7 := hbound (stateAt 7) (controlAt 7) ((width_cycle_checked ⟨7,by decide⟩).1)
  change weight*1+potential (stateAt 8)≤potential (stateAt 7)+allowance*1 at h7
  have h8 := hbound (stateAt 8) (controlAt 8) ((width_cycle_checked ⟨8,by decide⟩).1)
  change weight*0+potential (stateAt 9)≤potential (stateAt 8)+allowance*0 at h8
  have h9 := hbound (stateAt 9) (controlAt 9) ((width_cycle_checked ⟨9,by decide⟩).1)
  change weight*2+potential (stateAt 10)≤potential (stateAt 9)+allowance*0 at h9
  have h10 := hbound (stateAt 10) (controlAt 10) ((width_cycle_checked ⟨10,by decide⟩).1)
  change weight*0+potential (stateAt 11)≤potential (stateAt 10)+allowance*0 at h10
  have h11 := hbound (stateAt 11) (controlAt 11) ((width_cycle_checked ⟨11,by decide⟩).1)
  change weight*1+potential (stateAt 12)≤potential (stateAt 11)+allowance*1 at h11
  have h12 := hbound (stateAt 12) (controlAt 12) ((width_cycle_checked ⟨12,by decide⟩).1)
  change weight*0+potential (stateAt 13)≤potential (stateAt 12)+allowance*0 at h12
  have h13 := hbound (stateAt 13) (controlAt 13) ((width_cycle_checked ⟨13,by decide⟩).1)
  change weight*0+potential (stateAt 14)≤potential (stateAt 13)+allowance*0 at h13
  have h14 := hbound (stateAt 14) (controlAt 14) ((width_cycle_checked ⟨14,by decide⟩).1)
  change weight*2+potential (stateAt 15)≤potential (stateAt 14)+allowance*0 at h14
  have h15 := hbound (stateAt 15) (controlAt 15) ((width_cycle_checked ⟨15,by decide⟩).1)
  change weight*1+potential (stateAt 0)≤potential (stateAt 15)+allowance*1 at h15
  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  omega

theorem no_better_width_potential (weight allowance : Int)
    (potential : State → Int) (hstrict : 2*allowance<5*weight) :
    ¬(∀ s u, Valid s →
      weight*((step s u).2:Int)+potential (step s u).1≤
        potential s+allowance*(overflow s u:Int)) := by
  intro h
  have hrate := width_potential_rate_lower_bound weight allowance potential h
  omega

#print axioms width_cycle_checked
#print axioms width_cycle_totals
#print axioms width_potential_rate_lower_bound
#print axioms no_better_width_potential
end X07AdaptiveZeros.JointWidthCycle

