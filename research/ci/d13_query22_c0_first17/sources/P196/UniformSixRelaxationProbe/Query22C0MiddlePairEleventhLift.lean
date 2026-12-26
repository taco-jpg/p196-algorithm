import P196.UniformSixRelaxationProbe.Query22C0MiddlePairContinuation
import P196.UniformSixRelaxationProbe.Query22ShiftedTenthBoundary

/-! SAME-array depth-eleven lifts for the three middle C0 input pairs.
The previously reviewed Tenth profiles are reused unchanged. Boundary is
an explicit extra hypothesis: low10 and odd/even11 are not Tenth laws.
The middle pair (3,0) is excluded; pair (2,0) has one retained preimage,
and pair (4,0) has three correlated preimages. No hidden period, low11
law, selected witness, enumeration, or physical occurrence is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0MiddlePairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem decimal_quotient_one (n : Nat) (lower : 10≤n)
    (upper : n≤19) : n/10=1 := by
  omega

private theorem decimal_remainder_one (n : Nat) (lower : 10≤n)
    (upper : n≤19) : n%10+10=n := by
  have split := Nat.mod_add_div n 10
  rw [decimal_quotient_one n lower upper] at split
  simpa only [Nat.mul_one] using split

private theorem odd_small (y g v : Nat)
    (low : 0=(y+g)/10)
    (step : v=(y+g)%10+y%10) : v=2*y+g := by
  obtain ⟨_lower,upper⟩ := decimal_band (y+g) 0 low
  clear low
  have sumSmall : y+g<10 := by omega
  have ySmall : y<10 := by omega
  rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt ySmall] at step
  omega

private theorem row_eight_normalize (z b s y : Nat)
    (lower : 2≤z) (upper : z≤4) (bit : b≤1)
    (step : y=(z+9+b)%10+(s+1)%10) :
    y+1=z+b+(s+1)%10 := by
  have rem : (z+9+b)%10+10=z+9+b :=
    decimal_remainder_one (z+9+b) (by omega) (by omega)
  omega

private theorem even_preimages (w out v k e : Nat)
    (bitk : k≤1) (bite : e≤1) (boundv : v≤18)
    (low : k=(v+e)/10)
    (step : out=w+k+v%10) :
    (k=0 ∧ out=w+v) ∨
    (k=1 ∧ v=9 ∧ out=w+10) ∨
    (k=1 ∧ 10≤v ∧ out+9=w+v) := by
  obtain ⟨lower,upper⟩ := decimal_band (v+e) k low
  clear low
  by_cases zero : k=0
  · have small : v<10 := by omega
    have rem : v%10=v := Nat.mod_eq_of_lt small
    exact Or.inl ⟨zero,by simpa only [zero,Nat.add_zero,rem] using step⟩
  · have one : k=1 := by omega
    by_cases nine : v=9
    · exact Or.inr (Or.inl ⟨one,nine,
        by simpa only [one,nine,Nat.add_assoc] using step⟩)
    · have large : 10≤v := by omega
      have rem : v%10+10=v :=
        decimal_remainder_one v large (by omega)
      exact Or.inr (Or.inr ⟨one,large,by omega⟩)

private theorem two_preimages (y g v k e : Nat)
    (bitg : g≤1) (bitk : k≤1) (bite : e≤1) (boundv : v≤18)
    (linear : v=2*y+g) (low : k=(v+e)/10)
    (step : 5=4+k+v%10) :
    (y=0 ∧ g=1 ∧ v=1 ∧ k=0) ∨
    (y=5 ∧ g=0 ∧ v=10 ∧ k=1) := by
  have choices := even_preimages 4 5 v k e bitk bite boundv low step
  clear low step
  rcases choices with h | h | h <;> omega

private theorem three_preimages (y g v k e : Nat)
    (bitg : g≤1) (bitk : k≤1) (bite : e≤1) (boundv : v≤18)
    (linear : v=2*y+g) (low : k=(v+e)/10)
    (step : 6=6+k+v%10) : y=0 ∧ g=0 ∧ v=0 ∧ k=0 := by
  have choices := even_preimages 6 6 v k e bitk bite boundv low step
  clear low step
  rcases choices with h | h | h <;> omega

private theorem four_ten_preimages (y g v k e : Nat)
    (bitg : g≤1) (bitk : k≤1) (bite : e≤1) (boundv : v≤18)
    (linear : v=2*y+g) (low : k=(v+e)/10)
    (step : 10=8+k+v%10) :
    (y=1 ∧ g=0 ∧ v=2 ∧ k=0) ∨
    (y=5 ∧ g=1 ∧ v=11 ∧ k=1) := by
  have choices := even_preimages 8 10 v k e bitk bite boundv low step
  clear low step
  rcases choices with h | h | h <;> omega

private theorem four_fifteen_preimages (y g v k e : Nat)
    (bitg : g≤1) (bitk : k≤1) (bite : e≤1) (boundv : v≤18)
    (linear : v=2*y+g) (low : k=(v+e)/10)
    (step : 15=8+k+v%10) :
    (y=3 ∧ g=1 ∧ v=7 ∧ k=0) ∨
    (y=8 ∧ g=0 ∧ v=16 ∧ k=1) := by
  have choices := even_preimages 8 15 v k e bitk bite boundv low step
  clear low step
  rcases choices with h | h | h <;> omega

private theorem row_eight_edge (b s : Nat) (bound : s≤18)
    (step : 4=4+b+(s+1)%10) : b=0 ∧ s=9 := by
  by_cases small : s+1<10
  · rw [Nat.mod_eq_of_lt small] at step
    omega
  · have rem : (s+1)%10+10=s+1 :=
      decimal_remainder_one (s+1) (by omega) (by omega)
    omega

private structure BranchData (A L : Nat → Nat → Nat) (z : Nat) : Prop where
  linear : A 10 11=2*A 9 11+L 9 11
  low10 : L 10 10=(A 10 11+L 10 11)/10
  even10 : A 11 10=2*z+L 10 10+(A 10 11)%10
  row8 : A 9 11+1=z+L 8 11+(A 8 12+1)%10

private theorem branch_data {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (z : Nat) (lower : 2≤z) (upper : z≤4)
    (az : A 9 10=z) (lf : L 9 10=0) : BranchData A L z := by
  have long : A 8 11=A 9 10+9 :=
    Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten c0
      (r.bounds 8 (by decide) 11).2.1 (extra.low10 8 (by decide))
  have a811 : A 8 11=z+9 := by simpa only [az] using long
  rcases c0 with ⟨_l79,_l89,_l810,_a810,h810,_a99,_a109,_h99,h109,h910,
    _small,wform,_residue,_lifts⟩
  have w : A 10 10=2*z := by simpa only [az,lf,Nat.add_zero] using wform
  have high10 : H 10 10=(2*z)/10 := by
    simpa only [w,h109,Nat.add_zero] using
      (r.high 10 (by decide) 10 (by decide) (by decide))
  have h1010 : H 10 10=0 :=
    high10.trans (Nat.div_eq_of_lt (by omega))
  have low9 : 0=(A 9 11+L 9 11)/10 := by
    simpa only [lf] using (extra.low10 9 (by decide))
  have odd9 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11)%10 := by
    simpa only [h910,Nat.add_zero] using
      (extra.odd11 9 (by decide) (by decide))
  have linear : A 10 11=2*A 9 11+L 9 11 :=
    odd_small (A 9 11) (L 9 11) (A 10 11) low9 odd9
  have bit1010 : L 10 10≤1 := (r.bounds 10 (by decide) 10).2.1
  have firstSmall : 2*z+L 10 10<10 := by omega
  have even10 : A 11 10=2*z+L 10 10+(A 10 11)%10 := by
    simpa only [w,h1010,Nat.add_zero,Nat.mod_eq_of_lt firstSmall] using
      (r.even 10 (by decide) (by decide) 10 (by decide) (by decide))
  have high8 : H 8 11=(z+9+1)/10 := by
    simpa only [a811,h810] using (extra.high11 8 (by decide))
  have h811 : H 8 11=1 :=
    high8.trans (decimal_quotient_one (z+9+1) (by omega) (by omega))
  have even8 : A 9 11=(z+9+L 8 11)%10+(A 8 12+1)%10 := by
    simpa only [a811,h811] using (extra.even11 8 (by decide) (by decide))
  have row8 : A 9 11+1=z+L 8 11+(A 8 12+1)%10 :=
    row_eight_normalize z (L 8 11) (A 8 12) (A 9 11) lower upper
      (r.bounds 8 (by decide) 11).2.1 even8
  exact ⟨linear,extra.low10 10 (by decide),even10,row8⟩

def TwoLiftProfile (A L : Nat → Nat → Nat) : Prop :=
  A 9 11=5 ∧ L 9 11=0 ∧ A 10 11=10 ∧ L 10 10=1

def FourLiftCases (A L : Nat → Nat → Nat) : Prop :=
  (A 11 10=10 ∧ A 9 11=5 ∧ L 9 11=1 ∧ A 10 11=11 ∧ L 10 10=1) ∨
  (A 11 10=15 ∧ A 9 11=3 ∧ L 9 11=1 ∧ A 10 11=7 ∧ L 10 10=0 ∧
    L 8 11=0 ∧ A 8 12=9) ∨
  (A 11 10=15 ∧ A 9 11=8 ∧ L 9 11=0 ∧ A 10 11=16 ∧ L 10 10=1)

/-- Earlier depth-eleven preimages retain the complete original Tenth profiles. -/
def MiddleEleventhProfile (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0 ∧ SixProfile A L ∧ TwoLiftProfile A L) ∨
  (A 9 10=4 ∧ L 9 10=0 ∧ EightProfile A L ∧ FourLiftCases A L)

private theorem case_two {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (two : SixProfile A L) (az : A 9 10=2) (lf : L 9 10=0) :
    TwoLiftProfile A L := by
  have d := branch_data r extra c0 2 (by decide) (by decide) az lf
  have x : A 11 10=5 := two.1
  have choices := two_preimages (A 9 11) (L 9 11) (A 10 11) (L 10 10) (L 10 11)
    (r.bounds 9 (by decide) 11).2.1 (r.bounds 10 (by decide) 10).2.1
    (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).1
    d.linear d.low10 (by simpa only [x] using d.even10)
  rcases choices with ⟨y,_g,_v,_k⟩ | retained
  · have row8 := d.row8
    rw [y] at row8
    omega
  · exact retained

/-- Pair (3,0) contradicts the explicit row8 depth-eleven update.
Tenth Rules alone are not asserted to exclude this pair. -/
theorem c0_middle_three_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (three : ThreeProfile A L) (az : A 9 10=3) (lf : L 9 10=0) :
    False := by
  have d := branch_data r extra c0 3 (by decide) (by decide) az lf
  have x : A 11 10=6 := three.1
  obtain ⟨y,_g,_v,_k⟩ :=
    three_preimages (A 9 11) (L 9 11) (A 10 11) (L 10 10) (L 10 11)
      (r.bounds 9 (by decide) 11).2.1 (r.bounds 10 (by decide) 10).2.1
      (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).1
      d.linear d.low10 (by simpa only [x] using d.even10)
  have row8 := d.row8
  rw [y] at row8
  omega

private theorem case_four {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (eight : EightProfile A L) (az : A 9 10=4) (lf : L 9 10=0) :
    FourLiftCases A L := by
  have d := branch_data r extra c0 4 (by decide) (by decide) az lf
  rcases eight with ten | fifteen
  · have x : A 11 10=10 := ten.1
    have choices := four_ten_preimages
      (A 9 11) (L 9 11) (A 10 11) (L 10 10) (L 10 11)
      (r.bounds 9 (by decide) 11).2.1 (r.bounds 10 (by decide) 10).2.1
      (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).1
      d.linear d.low10 (by simpa only [x] using d.even10)
    rcases choices with ⟨y,_g,_v,_k⟩ | ⟨y,g,v,k⟩
    · have row8 := d.row8
      rw [y] at row8
      omega
    · exact Or.inl ⟨x,y,g,v,k⟩
  · have x : A 11 10=15 := fifteen.1
    have choices := four_fifteen_preimages
      (A 9 11) (L 9 11) (A 10 11) (L 10 10) (L 10 11)
      (r.bounds 9 (by decide) 11).2.1 (r.bounds 10 (by decide) 10).2.1
      (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).1
      d.linear d.low10 (by simpa only [x] using d.even10)
    rcases choices with ⟨y,g,v,k⟩ | ⟨y,g,v,k⟩
    · obtain ⟨b,s⟩ := row_eight_edge (L 8 11) (A 8 12)
        (r.bounds 8 (by decide) 12).1 (by simpa only [y] using d.row8)
      exact Or.inr (Or.inl ⟨x,y,g,v,k,b,s⟩)
    · exact Or.inr (Or.inr ⟨x,y,g,v,k⟩)

/-- The explicit extra Boundary excludes the middle pair (3,0).
This necessary classification retains the correlated earlier lifts. -/
theorem c0_middle_pair_eleventh_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (middle : MiddlePairProfile A L) : MiddleEleventhProfile A L := by
  rcases middle with ⟨az,lf,two⟩ | ⟨az,lf,three⟩ | ⟨az,lf,eight⟩
  · exact Or.inl ⟨az,lf,two,case_two r extra c0 two az lf⟩
  · exact False.elim (c0_middle_three_excluded r extra c0 three az lf)
  · exact Or.inr ⟨az,lf,eight,case_four r extra c0 eight az lf⟩

/-- Observed same-array middle-pair lifts, conditional on Boundary. -/
theorem observed_c0_middle_pair_eleventh {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (selected : MiddlePairCases A L) :
    MiddleEleventhProfile A L := by
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have middle := observed_c0_middle_pair_continuation r values inlets zero selected
  exact c0_middle_pair_eleventh_core r extra c0 middle

/-- The observed pair (3,0) is incompatible with the additional Boundary. -/
theorem observed_c0_middle_three_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (az : A 9 10=3) (lf : L 9 10=0) :
    False := by
  have result := observed_c0_middle_pair_eleventh r extra values inlets zero
    (Or.inr (Or.inl ⟨az,lf⟩))
  rcases result with ⟨two,_lf,_profile,_lift⟩ | ⟨four,_lf,_profile,_lift⟩
  · omega
  · omega

#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift.c0_middle_three_excluded
#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift.c0_middle_pair_eleventh_core
#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift.observed_c0_middle_pair_eleventh
#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift.observed_c0_middle_three_excluded
end UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
