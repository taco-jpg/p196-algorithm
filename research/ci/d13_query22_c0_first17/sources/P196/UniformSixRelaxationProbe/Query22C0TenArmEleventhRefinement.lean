import P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar
import P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement
import P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
import P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts

/-! Actual C0 ten-arm intersections. Additional spatial laws remain in explicit
Boundary. Existing profile and lift theorems are reused on the same arrays. -/
namespace UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement
open Query22ThirdObservedLapTenthRules Query22C0HighPairContinuation
open Query22C0MiddlePairEleventhLift Query22C0HighPairEleventhLifts
open Query22C0NineTailRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure TenArm (A L : Nat → Nat → Nat) : Prop where
  coefficient11 : A 11 10=10
  inlet11 : L 11 10=1
  coefficient12 : A 12 10=1

def TenArmModes (A L : Nat → Nat → Nat) : Prop :=
  (L 12 10=0 ∧ A 11 11=12+L 18 7 ∧ L 11 11+L 18 7=1 ∧ A 12 11=6+L 18 7) ∨
  (L 12 10=1 ∧ A 11 11=17 ∧ L 11 11=L 18 7 ∧ A 12 11=15+L 18 7)

structure TenTwoPorts (A L : Nat → Nat → Nat) : Prop where
  bit18 : L 18 7=0
  inlet10 : L 10 11=1
  twelfth10 : A 10 12=9
  eleventh11 : A 11 11=12
  inlet11 : L 11 11=1
  inlet12 : L 12 10=0
  eleventh12 : A 12 11=6

private theorem small_high (a b h : Nat) (small : a≤8) (bit : b≤1)
    (eq : h=(a+b)/10) : h=0 := by omega

private theorem one_high (a b h : Nat) (lower : 10≤a) (upper : a≤18)
    (bit : b≤1) (eq : h=(a+b)/10) : h=1 := by omega

private theorem eleven_upper (t q u : Nat) (bit : t≤1)
    (step : u=(11+t)%10+(q+1)%10) : u≤11 := by
  have first : (11+t)%10=1+t := by
    clear step
    omega
  have rem : (q+1)%10<10 := Nat.mod_lt (q+1) (by decide)
  rw [first] at step
  omega

private theorem two_maximum (t q u : Nat) (bit : t≤1) (bound : q≤18)
    (lower : 12≤u) (step : u=(2+t)%10+q%10) :
    u=12 ∧ t=1 ∧ q=9 := by
  have first : (2+t)%10=2+t := Nat.mod_eq_of_lt (by omega)
  have rem : q%10<10 := Nat.mod_lt q (by decide)
  rw [first] at step
  have uvalue : u=12 := by omega
  have tvalue : t=1 := by omega
  have qrem : q%10=9 := by omega
  exact ⟨uvalue,tvalue,by omega⟩

private theorem ten_arm_of_eight {A L : Nat → Nat → Nat}
    (p : EightProfile A L) (selected : A 11 10=10) : TenArm A L := by
  rcases p with ⟨x,l,n,_rest⟩ | ⟨x,_rest⟩
  · exact ⟨x,l,n⟩
  · omega

theorem ten_arm_late_modes {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (arm : TenArm A L) (tail : Refinement A L H) : TenArmModes A L := by
  have high12 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h12 : H 12 10=0 := small_high 1 (H 12 9) (H 12 10)
    (by decide) (r.bounds 12 (by decide) 9).2.2
    (by simpa only [arm.coefficient12] using high12)
  have even12 := r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have modes := Query22C0LaterEleventhScalar.later_twelve_modes
    (L 18 7) 1 (L 12 10) (A 12 11) (L 12 11)
    (r.bounds 18 (by decide) 7).2.1 (Or.inl rfl)
    (r.bounds 12 (by decide) 10).2.1 (r.bounds 12 (by decide) 11).2.1
    (r.bounds 12 (by decide) 11).1 (extra.low10 12 (by decide))
    (by simpa only [tail.tenth13,arm.coefficient12,h12] using even12)
  have high11 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h11 : H 11 10=1 := one_high 10 (H 11 9) (H 11 10)
    (by decide) (by decide) (r.bounds 11 (by decide) 9).2.2
    (by simpa only [arm.coefficient11] using high11)
  exact Query22C0LaterEleventhScalar.ten_preimages
    (L 18 7) (L 12 10) (A 12 11) (A 11 11) (L 11 11)
    (r.bounds 18 (by decide) 7).2.1 (r.bounds 11 (by decide) 11).2.1
    (r.bounds 11 (by decide) 11).1 modes
    (by simpa only [arm.inlet11] using (extra.low10 11 (by decide)))
    (by simpa only [h11] using (extra.odd11 11 (by decide) (by decide)))

theorem ten_arm_earlier_eleven_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (arm : TenArm A L) (tail : Refinement A L H)
    (earlier : A 10 11=11) : False := by
  have modes := ten_arm_late_modes r extra arm tail
  have high10 := extra.high11 10 (by decide)
  have h10 : H 10 11=1 := one_high 11 (H 10 10) (H 10 11)
    (by decide) (by decide) (r.bounds 10 (by decide) 10).2.2
    (by simpa only [earlier] using high10)
  have upper : A 11 11≤11 := eleven_upper
    (L 10 11) (A 10 12) (A 11 11) (r.bounds 10 (by decide) 11).2.1
    (by simpa only [earlier,h10] using (extra.even11 10 (by decide) (by decide)))
  rcases modes with ⟨_k,u,_j,_n⟩ | ⟨_k,u,_j,_n⟩ <;> omega


theorem ten_arm_earlier_two_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (arm : TenArm A L) (tail : Refinement A L H)
    (earlier : A 10 11=2) : TenTwoPorts A L := by
  have modes := ten_arm_late_modes r extra arm tail
  have lower : 12≤A 11 11 := by
    rcases modes with ⟨_k,u,_j,_n⟩ | ⟨_k,u,_j,_n⟩ <;> omega
  have high10 := extra.high11 10 (by decide)
  have h10 : H 10 11=0 := small_high 2 (H 10 10) (H 10 11)
    (by decide) (r.bounds 10 (by decide) 10).2.2
    (by simpa only [earlier] using high10)
  obtain ⟨u,t,q⟩ := two_maximum (L 10 11) (A 10 12) (A 11 11)
    (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 12).1 lower
    (by simpa only [earlier,h10,Nat.add_zero] using
      (extra.even11 10 (by decide) (by decide)))
  rcases modes with ⟨k,uform,jform,nform⟩ | ⟨_k,uform,_jform,_nform⟩
  · have bzero : L 18 7=0 := by omega
    exact { bit18 := bzero, inlet10 := t, twelfth10 := q, eleventh11 := u,
      inlet11 := by omega, inlet12 := k, eleventh12 := by omega }
  · omega

theorem observed_middle_four_ten_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=4) (lf : L 9 10=0) (selected : A 11 10=10) :
    False := by
  have middle := observed_c0_middle_pair_eleventh r extra values inlets zero
    (Or.inr (Or.inr ⟨az,lf⟩))
  rcases middle with ⟨two,_lf,_p,_lifts⟩ | ⟨_four,_lf,p,lifts⟩
  · omega
  · have arm := ten_arm_of_eight p selected
    have tail := observed_six_eight_nine_tail_refinement r values inlets (Or.inr p)
    rcases lifts with ⟨_x,_a,_l,earlier,_k⟩ | ⟨x,_rest⟩ | ⟨x,_rest⟩
    · exact ten_arm_earlier_eleven_excluded r extra arm tail earlier
    · omega
    · omega

def HighEightTenProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 9 10=8 ∧ L 9 10=1 ∧ EightProfile A L ∧ EightLifts A L ∧
  Refinement A L H ∧
  (A 9 11=11 ∧ L 9 11=0 ∧ A 10 11=2 ∧ L 10 10=0) ∧ TenTwoPorts A L

theorem observed_high_eight_ten_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=8) (lf : L 9 10=1) (selected : A 11 10=10) :
    HighEightTenProfile A L H := by
  have high := observed_c0_high_pair_eleventh_lifts r values inlets zero
    (Or.inr (Or.inr (Or.inr ⟨az,lf⟩))) extra
  rcases high with ⟨five,_lf,_p,_lifts⟩ | ⟨six,_lf,_p,_lifts⟩ |
    ⟨seven,_lf,_p,_lifts⟩ | ⟨_eight,_lf,p,lifts⟩
  · omega
  · omega
  · omega
  · have arm := ten_arm_of_eight p selected
    have tail := observed_six_eight_nine_tail_refinement r values inlets (Or.inr p)
    have kept := lifts
    rcases lifts with ⟨_x,early⟩ | ⟨x,_rest⟩
    · rcases early with ⟨a,l,m,g⟩ | ⟨_a,_l,m,_g⟩
      · exact ⟨az,lf,p,kept,tail,⟨a,l,m,g⟩,
          ten_arm_earlier_two_refinement r extra arm tail m⟩
      · exact False.elim (ten_arm_earlier_eleven_excluded r extra arm tail m)
    · omega

#print axioms UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement.ten_arm_late_modes
#print axioms UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement.ten_arm_earlier_eleven_excluded
#print axioms UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement.ten_arm_earlier_two_refinement
#print axioms UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement.observed_middle_four_ten_excluded
#print axioms UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement.observed_high_eight_ten_refinement
end UniformSixRelaxationProbe.Query22C0TenArmEleventhRefinement
