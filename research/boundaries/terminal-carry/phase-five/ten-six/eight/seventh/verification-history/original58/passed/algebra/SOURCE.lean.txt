import P196.W20ScalarT240.Terminal5TenSixEightSixthAlgebra

namespace W20ScalarT240.Terminal5TenSixEightSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def seventh6 (q s a : Nat) : Nat := (s+q/10)%10+(s+a)%10
def seventh7 (r u b : Nat) : Nat :=
  (u+(r+1)/10)%10+(r+(u+b)/10)%10
def seventh8 (v c : Nat) : Nat := v%10+(v+c)%10
def sixth9 (w d : Nat) : Nat := (w+1)%10+(18+(w+d)/10)%10
def sixth10 (x i : Nat) : Nat := (x+1)%10+(x+i)%10
def sixth11 (y j : Nat) : Nat := (y+1)%10+(18+(y+j)/10)%10

/-- Exact terminal coordinates of the literal step, including the drop at8. -/
theorem image5_last (q s a : Nat) :
    (step 5 [7,10,6,5,8,q,s] a).getD 6 0=seventh6 q s a := by
  rfl

theorem image6_last (r u b : Nat) :
    (step 6 [15,0,13,10,17,r,u] b).getD 6 0=seventh7 r u b := by
  rfl

theorem image7_last (v c : Nat) :
    (step 7 [10,6,4,5,9,9,v] c).getD 6 0=seventh8 v c := by
  rfl

theorem image8_last (w d : Nat) :
    (step 8 [1,13,8,10,18,18,w] d).getD 5 0=sixth9 w d := by
  rfl

theorem image9_last (x i : Nat) :
    (step 9 [5,12,9,10,18,x] i).getD 5 0=sixth10 x i := by
  rfl

theorem image10_last (y j : Nat) :
    (step 10 [11,5,0,2,18,y] j).getD 5 0=sixth11 y j := by
  rfl

theorem seventh8_linear (v c : Nat) (gate : (v+c)/10=0) :
    v≤9 ∧ seventh8 v c=2*v+c := by
  unfold seventh8
  omega

theorem zero_seventh_inverse (r u b : Nat)
    (rvalues : r=1 ∨ r=10) (ub : u≤18) (bb : b≤1)
    (zero : seventh7 r u b=0) :
    r=10 ∧ u=9 ∧ b=0 := by
  have quo : (u+b)/10≤1 := by omega
  rcases rvalues with rfl | rfl
  · have right : (1+(u+b)/10)%10=1+(u+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    unfold seventh7 at zero
    rw [right] at zero
    omega
  · have right : (10+(u+b)/10)%10=(u+b)/10 := by
      have cases : (u+b)/10=0 ∨ (u+b)/10=1 := by omega
      rcases cases with h | h <;> rw [h] <;> rfl
    unfold seventh7 at zero
    rw [right] at zero
    change (u+1)%10+(u+b)/10=0 at zero
    have quotientZero : (u+b)/10=0 := by omega
    have residueZero : (u+1)%10=0 := by omega
    have decomposition := Nat.mod_add_div (u+1) 10
    have nine : u=9 := by omega
    exact ⟨rfl,nine,by omega⟩

theorem source6_low_exit (l : Nat) (hl : l≤1) :
    (norm [15,0,13,10,17,10,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

/-- These five ports retain independent d8/j10 inlets without restricting them. -/
def HighPort (v c i k z : Nat) : Prop :=
  (v=1 ∧ c=1 ∧ i=0 ∧ z=14 ∧ k=0) ∨
  (v=6 ∧ c=0 ∧ i=0 ∧ z=14 ∧ k=0) ∨
  (v=3 ∧ c=1 ∧ i=1 ∧ z=14 ∧ k=0) ∨
  (v=8 ∧ c=0 ∧ i=1 ∧ z=14 ∧ k=0) ∨
  (v=9 ∧ c=0 ∧ i=1 ∧ z=18 ∧ k=1)

theorem high_tail_inverse (v c d i j k w x y z : Nat)
    (cb : c≤1) (db : d≤1) (ib : i≤1) (jb : j≤1)
    (middle : (v+c)/10=0)
    (wimage : w=seventh8 v c) (ximage : x=sixth9 w d)
    (yimage : y=sixth10 x i) (zimage : z=sixth11 y j)
    (later : (x+i)/10=1)
    (terminal : (z=14 ∧ k=0) ∨ (z=18 ∧ k=1)) :
    HighPort v c i k z := by
  have delayed_inverse (s b n : Nat) (sb : s≤18) (bb : b≤1)
      (value : n=(s+1)%10+8+(s+b)/10) :
      (s≤8 ∧ n=s+9) ∨ (s=9 ∧ n=8+b) ∨ (10≤s ∧ n=s) := by
    by_cases small : s≤8
    · have quotient : (s+b)/10=0 := by omega
      have residue : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
      rw [quotient,residue] at value
      exact Or.inl ⟨small,by omega⟩
    · by_cases nine : s=9
      · have quotient : (9+b)/10=b := by omega
        rw [nine,quotient] at value
        change n=8+b at value
        exact Or.inr (Or.inl ⟨nine,value⟩)
      · have ten : 10≤s := by omega
        have quotient : (s+b)/10=1 := by omega
        have nextQuotient : (s+1)/10=1 := by omega
        have decomposition := Nat.mod_add_div (s+1) 10
        have residue : (s+1)%10=s-9 := by omega
        rw [quotient,residue] at value
        exact Or.inr (Or.inr ⟨ten,by omega⟩)
  have ordinary_inverse (s b n : Nat) (sb : s≤18) (bb : b≤1)
      (gate : (s+b)/10=1)
      (value : n=(s+1)%10+(s+b)%10) :
      (s=9 ∧ b=1 ∧ n=0) ∨ (10≤s ∧ n+19=2*s+b) := by
    have lower : 9≤s := by omega
    by_cases nine : s=9
    · have one : b=1 := by omega
      have valueZero : n=0 := by simpa only [nine,one] using value
      exact Or.inl ⟨nine,one,valueZero⟩
    · have ten : 10≤s := by omega
      have nextQuotient : (s+1)/10=1 := by omega
      have firstDecomposition := Nat.mod_add_div (s+1) 10
      have secondDecomposition := Nat.mod_add_div (s+b) 10
      have firstResidue : (s+1)%10=s-9 := by omega
      have secondResidue : (s+b)%10=s+b-10 := by omega
      rw [firstResidue,secondResidue] at value
      exact Or.inr ⟨ten,by omega⟩
  have wl : w=2*v+c := wimage.trans (seventh8_linear v c middle).2
  have wb : w≤18 := by omega
  have wq : (w+d)/10≤1 := by omega
  have wright : (18+(w+d)/10)%10=8+(w+d)/10 := by
    have cutCases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
    rcases cutCases with h | h <;> rw [h] <;> rfl
  unfold sixth9 at ximage
  rw [wright] at ximage
  have xb : x≤18 := by omega
  have xstage := delayed_inverse w d x wb db
    (by simpa only [Nat.add_assoc] using ximage)
  unfold sixth10 at yimage
  have yb : y≤18 := by omega
  have ystage := ordinary_inverse x i y xb ib later yimage
  have yq : (y+j)/10≤1 := by omega
  have yright : (18+(y+j)/10)%10=8+(y+j)/10 := by
    have cutCases : (y+j)/10=0 ∨ (y+j)/10=1 := by omega
    rcases cutCases with h | h <;> rw [h] <;> rfl
  unfold sixth11 at zimage
  rw [yright] at zimage
  have zstage := delayed_inverse y j z yb jb
    (by simpa only [Nat.add_assoc] using zimage)
  rcases terminal with h14 | h18
  · have ys : y=5 ∨ y=14 := by
      rcases zstage with h | h | h <;> omega
    rcases ys with y5 | y14
    · have xi : x=12 ∧ i=0 := by
        rcases ystage with h | h <;> omega
      have ws : w=3 ∨ w=12 := by
        rcases xstage with h | h | h <;> omega
      rcases ws with w3 | w12
      · have source : v=1 ∧ c=1 := by omega
        exact Or.inl ⟨source.1,source.2,xi.2,h14.1,h14.2⟩
      · have source : v=6 ∧ c=0 := by omega
        exact Or.inr (Or.inl ⟨source.1,source.2,xi.2,h14.1,h14.2⟩)
    · have xi : x=16 ∧ i=1 := by
        rcases ystage with h | h <;> omega
      have ws : w=7 ∨ w=16 := by
        rcases xstage with h | h | h <;> omega
      rcases ws with w7 | w16
      · have source : v=3 ∧ c=1 := by omega
        exact Or.inr (Or.inr (Or.inl
          ⟨source.1,source.2,xi.2,h14.1,h14.2⟩))
      · have source : v=8 ∧ c=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨source.1,source.2,xi.2,h14.1,h14.2⟩)))
  · have y18 : y=18 := by
      rcases zstage with h | h | h <;> omega
    have xi : x=18 ∧ i=1 := by
      rcases ystage with h | h <;> omega
    have w18 : w=18 := by
      rcases xstage with h | h | h <;> omega
    have source : v=9 ∧ c=0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨source.1,source.2,xi.2,h18.1,h18.2⟩)))

theorem high_port_values (v c i k z : Nat) (p : HighPort v c i k z) :
    v=1 ∨ v=3 ∨ v=6 ∨ v=8 ∨ v=9 := by
  unfold HighPort at p
  omega

theorem high_source_values (q E s a b v c i k z : Nat)
    (source : Terminal5TenSixEightSixth.SourcePort q E)
    (sb : s≤18) (ab : a≤1) (bb : b≤1)
    (inlet : (s+a)/10=E)
    (vimage : v=seventh7 (Terminal5TenSixEightSixth.u6 q E)
      (seventh6 q s a) b)
    (high : HighPort v c i k z) :
    (q=10 ∧ s ∈ [9,10,12,13,15,16,17,18]) ∨
    (q=15 ∧ s ∈ [0,2,3,4,5,6,7,8,9]) := by
  have vc := high_port_values v c i k z high
  have abit : a=0 ∨ a=1 := by omega
  rcases source with ten | fifteen
  · rcases ten with ⟨rfl,rfl⟩
    have not11 : s≠11 := by
      intro eq
      subst s
      rcases abit with rfl | rfl <;>
        simp only [Terminal5TenSixEightSixth.u6,seventh6,seventh7] at vimage <;> omega
    have not14 : s≠14 := by
      intro eq
      subst s
      rcases abit with rfl | rfl <;>
        simp only [Terminal5TenSixEightSixth.u6,seventh6,seventh7] at vimage <;> omega
    apply Or.inl
    refine ⟨rfl,?_⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega
  · rcases fifteen with ⟨rfl,rfl⟩
    have not1 : s≠1 := by
      intro eq
      subst s
      rcases abit with rfl | rfl <;>
        simp only [Terminal5TenSixEightSixth.u6,seventh6,seventh7] at vimage <;> omega
    apply Or.inr
    refine ⟨rfl,?_⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    omega

/-- Fixed counterexamples to withdrawn delayed-digit notes; not caps models. -/
theorem normal5_local_control :
    (step 5 [7,10,6,5,8,10,9] 1).getD 6 0=0 ∧
    (9+10/10)%10+(10+1)%10=1 := by
  decide

theorem normal7_local_control :
    (step 7 [10,6,4,5,9,9,4] 1).getD 6 0=9 ∧ 4+9=13 := by
  decide

theorem normal9_local_control :
    (step 9 [5,12,9,10,18,9] 1).getD 5 0=0 ∧ (9+1)%10+9=9 := by
  decide

#print axioms image5_last
#print axioms image6_last
#print axioms image7_last
#print axioms image8_last
#print axioms image9_last
#print axioms image10_last
#print axioms seventh8_linear
#print axioms zero_seventh_inverse
#print axioms source6_low_exit
#print axioms high_tail_inverse
#print axioms high_port_values
#print axioms high_source_values
#print axioms normal5_local_control
#print axioms normal7_local_control
#print axioms normal9_local_control
end W20ScalarT240.Terminal5TenSixEightSeventh
