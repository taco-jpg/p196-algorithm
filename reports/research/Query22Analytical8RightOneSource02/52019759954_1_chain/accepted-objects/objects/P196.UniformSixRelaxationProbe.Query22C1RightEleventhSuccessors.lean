import P196.UniformSixRelaxationProbe.Query22RightCarryFourteenExcluded

/-! Necessary right-hand successors under the SAME-array C1 boundary.
The coefficient15 alternative is retained, including its free next carry.
Only the explicit shifted boundary supplies low10/high11/update11 laws.
There is no depth12 update, hidden period, selected model, or C1 exclusion. -/
namespace UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_small_high (a p q : Nat)
    (ha : a≤8) (hp : p≤1) (high : q=(a+p)/10) : q=0 := by
  omega

private theorem scalar_fourteen_high (p q : Nat)
    (hp : p≤1) (high : q=(14+p)/10) : q=1 := by
  omega

private theorem scalar_nine_high (p q : Nat)
    (hp : p≤1) (high : q=(9+p)/10) : q=p := by
  omega

private theorem scalar_even_upper (s e a p h x : Nat)
    (hs : s=5 ∨ s=14) (he : e≤1) (ha : a≤18) (hp : p≤1)
    (high : h=(s+p)/10)
    (even : x=(s+e)%10+(a+h)%10) :
    x≤15 ∧ (x=15 → s=5 ∧ e=1 ∧ a=9) := by
  rcases hs with hs | hs
  · subst s
    have hh : h=0 :=
      scalar_small_high 5 p h (by decide) hp high
    rw [hh] at even
    have erem : (5+e)%10=5+e :=
      Nat.mod_eq_of_lt (by omega)
    have arem : a%10<10 := Nat.mod_lt a (by decide)
    have eq : x=5+e+a%10 := by
      simpa only [erem,Nat.add_zero] using even
    refine ⟨by omega,?_⟩
    intro hx
    have eone : e=1 := by omega
    have anine : a=9 := by omega
    exact ⟨rfl,eone,anine⟩
  · subst s
    have hh : h=1 := scalar_fourteen_high p h hp high
    rw [hh] at even
    have erem : (14+e)%10=4+e := by omega
    have arem : (a+1)%10<10 := Nat.mod_lt (a+1) (by decide)
    have bound : x≤14 := by omega
    refine ⟨by omega,?_⟩
    intro hx
    omega

private theorem scalar_low_pair (x p y q : Nat)
    (hx : x≤15) (hp : p≤1) (hq : q≤1)
    (lowx : 1=(x+p)/10) (lowy : 1=(y+q)/10)
    (odd : y=(x+p)%10+x%10) :
    ((x=9 ∨ x=14) ∧ p=1 ∧ y=9 ∧ q=1) ∨
      (x=15 ∧ y=10+p) := by
  have xband : 10≤x+p ∧ x+p≤19 := by omega
  have yband : 10≤y+q ∧ y+q≤19 := by omega
  by_cases hnine : x=9
  · have pone : p=1 := by omega
    have ynine : y=9 := by omega
    have qone : q=1 := by omega
    exact Or.inl ⟨Or.inl hnine,pone,ynine,qone⟩
  · have xge : 10≤x := by omega
    have remx : x%10+10=x := by omega
    have remxp : (x+p)%10+10=x+p := by omega
    have balance : y+20=2*x+p := by omega
    by_cases hfifteen : x=15
    · exact Or.inr ⟨hfifteen,by omega⟩
    · have xfourteen : x=14 := by omega
      have pone : p=1 := by omega
      have ynine : y=9 := by omega
      have qone : q=1 := by omega
      exact Or.inl ⟨Or.inr xfourteen,pone,ynine,qone⟩

private theorem scalar_zero_first (y z : Nat)
    (even : z=(9+1)%10+(y+1)%10) :
    z=(y+1)%10 := by
  omega

private theorem scalar_nine_remainder (z : Nat)
    (hz : z=(9+1)%10) : z=0 := by
  omega

private theorem scalar_ten_bit_remainder (p z : Nat)
    (hp : p≤1) (hz : z=((10+p)+1)%10) : z=1+p := by
  omega

private theorem scalar_alternative_bound (z p : Nat)
    (hp : p≤1) (hz : z=0 ∨ z=1+p) : z≤2 := by
  rcases hz with hz | hz
  · omega
  · omega

private theorem scalar_two_tens (z : Nat)
    (hz : z=(9+1)%10+(9+1)%10) : z=0 := by
  omega

private theorem scalar_zero_odd (z : Nat)
    (hz : z=(0+0)%10+(0+0)%10) : z=0 := by
  omega

private theorem scalar_small_carry_projection (a b e p q : Nat)
    (ha : a≤8)
    (profile : Query22TenthCarryCompatibility.CarryBoundary a b e p q) :
    b=0 ∧ q=0 := by
  rcases profile with ⟨_,hb,hq⟩ | ⟨hnine,_,_⟩ | ⟨hlarge,_,_⟩
  · exact ⟨hb,hq⟩
  · omega
  · omega

private theorem scalar_double_bound (z e y : Nat)
    (hz : z≤2) (he : e≤1) (hy : y=2*z+e) : y≤5 := by
  omega

def EleventhCases (A L : Nat → Nat → Nat) : Prop :=
  (((A 9 11=9 ∨ A 9 11=14) ∧ L 9 11=1 ∧
    A 10 11=9 ∧ L 10 11=1 ∧ A 11 10=0) ∨
   (A 8 11=5 ∧ L 8 11=1 ∧ A 8 12=9 ∧ A 9 11=15 ∧
    A 10 11=10+L 9 11 ∧ A 11 10=1+L 9 11))

structure RightEleventhProfile (A L H : Nat → Nat → Nat) : Prop where
  eleventh_cases : EleventhCases A L
  ninth_eleventh_bound : A 9 11≤15
  eleventh_ninth_zero : A 11 9=0
  eleventh_tenth_bound : A 11 10≤2
  eleventh_low_nine_zero : L 11 9=0
  eleventh_high_eight_zero : H 11 8=0
  eleventh_high_nine_zero : H 11 9=0
  eleventh_high_ten_zero : H 11 10=0
  twelfth_ninth_zero : A 12 9=0
  twelfth_tenth_balance : A 12 10=2*A 11 10+L 11 10
  twelfth_tenth_bound : A 12 10≤5
  twelfth_low_nine_zero : L 12 9=0

/-- All premises refer to identical arrays. The exceptional coefficient15
case and its unmentioned carries remain available. -/
theorem c1_right_eleventh_successors_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (seam : Query22NinthOverlapSeamRigidity.OverlapSeamProfile A L)
    (one : L 9 9=1)
    (modes : Query22RightCarryFourteenExcluded.TwoModes A L) :
    RightEleventhProfile A L H := by
  have tail := Query22NinthOverlapTailProfile.ninth_overlap_tail_profile_core
    A L H r.base.current seam
  have anchors : A 9 9=4 ∧ A 10 9=9 ∧ L 10 9=1 := by
    rcases tail.2 with ⟨_,zero,_,_⟩ | ⟨a99,_,a109,_,l109⟩
    · have bad : (0 : Nat)=1 := zero.symm.trans one
      cases bad
    · exact ⟨a99,a109,l109⟩
  rcases anchors with ⟨a99,a109,l109⟩
  have seam_coefficients : A 10 8=14 ∧ A 11 8=5 := by
    rcases seam with ⟨_,_,_,_,_,rows⟩
    rcases rows with ⟨_,_,_,_,_,a108,a118,_,_,_⟩
    exact ⟨a108,a118⟩
  rcases seam_coefficients with ⟨a108,a118⟩
  rcases modes with ⟨l910,l1010,a1010,a910,modes8⟩
  have s_modes : A 8 11=5 ∨ A 8 11=14 := by
    rcases modes8 with ⟨s,_⟩ | ⟨s,_⟩
    · exact Or.inl s
    · exact Or.inr s

  have high99 : H 9 9=(A 9 9+H 9 8)/10 :=
    r.high 9 (by decide) 9 (by decide) (by decide)
  have h99 : H 9 9=0 :=
    scalar_small_high 4 (H 9 8) (H 9 9) (by decide)
      (r.bounds 9 (by decide) 8).2.2
      (by simpa only [a99] using high99)
  have high910 : H 9 10=(A 9 10+H 9 9)/10 :=
    r.high 9 (by decide) 10 (by decide) (by decide)
  have h910 : H 9 10=0 :=
    scalar_nine_high 0 (H 9 10) (by decide)
      (by simpa only [a910,h99] using high910)
  have high108 : H 10 8=(A 10 8+H 10 7)/10 :=
    r.high 10 (by decide) 8 (by decide) (by decide)
  have h108 : H 10 8=1 :=
    scalar_fourteen_high (H 10 7) (H 10 8)
      (r.bounds 10 (by decide) 7).2.2
      (by simpa only [a108] using high108)
  have high109 : H 10 9=(A 10 9+H 10 8)/10 :=
    r.high 10 (by decide) 9 (by decide) (by decide)
  have h109 : H 10 9=1 :=
    scalar_nine_high 1 (H 10 9) (by decide)
      (by simpa only [a109,h108] using high109)
  have high1010 : H 10 10=(A 10 10+H 10 9)/10 :=
    r.high 10 (by decide) 10 (by decide) (by decide)
  have h1010 : H 10 10=1 :=
    scalar_nine_high 1 (H 10 10) (by decide)
      (by simpa only [a1010,h109] using high1010)

  have high811 : H 8 11=(A 8 11+H 8 10)/10 :=
    extra.high11 8 (by decide)
  have even811 : A 9 11=(A 8 11+L 8 11)%10+(A 8 12+H 8 11)%10 :=
    extra.even11 8 (by decide) (by decide)
  have upper : A 9 11≤15 ∧
      (A 9 11=15 → A 8 11=5 ∧ L 8 11=1 ∧ A 8 12=9) :=
    scalar_even_upper (A 8 11) (L 8 11) (A 8 12)
      (H 8 10) (H 8 11) (A 9 11)
      s_modes (r.bounds 8 (by decide) 11).2.1
      (r.bounds 8 (by decide) 12).1
      (r.bounds 8 (by decide) 10).2.2 high811 even811
  have low911 : 1=(A 9 11+L 9 11)/10 := by
    simpa only [l910] using extra.low10 9 (by decide)
  have low1011 : 1=(A 10 11+L 10 11)/10 := by
    simpa only [l1010] using extra.low10 10 (by decide)
  have odd911 : A 10 11=(A 9 11+L 9 11)%10+(A 9 11+H 9 10)%10 :=
    extra.odd11 9 (by decide) (by decide)
  have odd911_zero : A 10 11=(A 9 11+L 9 11)%10+A 9 11%10 := by
    simpa only [h910,Nat.add_zero] using odd911
  have alternatives :=
    scalar_low_pair (A 9 11) (L 9 11) (A 10 11) (L 10 11)
      upper.1 (r.bounds 9 (by decide) 11).2.1
      (r.bounds 10 (by decide) 11).2.1 low911 low1011 odd911_zero

  have even109 : A 11 9=(A 10 9+L 10 9)%10+(A 10 10+H 10 9)%10 :=
    r.even 10 (by decide) (by decide) 9 (by decide) (by decide)
  have a119 : A 11 9=0 :=
    scalar_two_tens (A 11 9)
      (by simpa only [a109,l109,a1010,h109] using even109)
  have even1010 : A 11 10=(A 10 10+L 10 10)%10+(A 10 11+H 10 10)%10 :=
    r.even 10 (by decide) (by decide) 10 (by decide) (by decide)
  have z_eq : A 11 10=(A 10 11+1)%10 :=
    scalar_zero_first (A 10 11) (A 11 10)
      (by simpa only [a1010,l1010,h1010] using even1010)
  have choices : EleventhCases A L := by
    rcases alternatives with ⟨xs,pone,ynine,qone⟩ | ⟨xfifteen,ybit⟩
    · have zzero : A 11 10=0 :=
        scalar_nine_remainder (A 11 10)
          (by simpa only [ynine] using z_eq)
      exact Or.inl ⟨xs,pone,ynine,qone,zzero⟩
    · rcases upper.2 xfifteen with ⟨sfive,eone,anine⟩
      have zbit : A 11 10=1+L 9 11 :=
        scalar_ten_bit_remainder (L 9 11) (A 11 10)
          (r.bounds 9 (by decide) 11).2.1
          (by simpa only [ybit] using z_eq)
      exact Or.inr ⟨sfive,eone,anine,xfifteen,ybit,zbit⟩
  have z_alternatives : A 11 10=0 ∨ A 11 10=1+L 9 11 := by
    rcases choices with ⟨_,_,_,_,hz⟩ | ⟨_,_,_,_,_,hz⟩
    · exact Or.inl hz
    · exact Or.inr hz
  have z_bound : A 11 10≤2 :=
    scalar_alternative_bound (A 11 10) (L 9 11)
      (r.bounds 9 (by decide) 11).2.1 z_alternatives
  have carries11 : L 11 9=0 ∧ H 11 10=0 :=
    scalar_small_carry_projection
      (A 11 10) (L 11 9) (L 11 10) (H 11 9) (H 11 10)
      (Nat.le_trans z_bound (by decide))
      (Query22TenthCarryCompatibility.tenth_carry_profile r 11 (by decide))
  rcases carries11 with ⟨l119,h1110⟩

  have high118 : H 11 8=(A 11 8+H 11 7)/10 :=
    r.high 11 (by decide) 8 (by decide) (by decide)
  have h118 : H 11 8=0 :=
    scalar_small_high 5 (H 11 7) (H 11 8) (by decide)
      (r.bounds 11 (by decide) 7).2.2
      (by simpa only [a118] using high118)
  have odd119 : A 12 9=(A 11 9+L 11 9)%10+(A 11 9+H 11 8)%10 :=
    r.odd 11 (by decide) (by decide) 9 (by decide) (by decide)
  have a129 : A 12 9=0 :=
    scalar_zero_odd (A 12 9)
      (by simpa only [a119,l119,h118] using odd119)
  have high119 : H 11 9=(A 11 9+H 11 8)/10 :=
    r.high 11 (by decide) 9 (by decide) (by decide)
  have h119 : H 11 9=0 :=
    scalar_small_high 0 0 (H 11 9) (by decide) (by decide)
      (by simpa only [a119,h118] using high119)
  have odd_balance : A 12 10+10*(L 11 9+H 11 10)=
      2*A 11 10+L 11 10+H 11 9 :=
    Query22TenthCarryCompatibility.tenth_odd_balance
      r 11 (by decide) (by decide)
  have a1210_balance : A 12 10=2*A 11 10+L 11 10 := by
    simpa only [l119,h1110,h119,Nat.zero_add,Nat.add_zero,Nat.mul_zero]
      using odd_balance
  have a1210_bound : A 12 10≤5 :=
    scalar_double_bound (A 11 10) (L 11 10) (A 12 10)
      z_bound (r.bounds 11 (by decide) 10).2.1 a1210_balance
  have carries12 : L 12 9=0 ∧ H 12 10=0 :=
    scalar_small_carry_projection
      (A 12 10) (L 12 9) (L 12 10) (H 12 9) (H 12 10)
      (Nat.le_trans a1210_bound (by decide))
      (Query22TenthCarryCompatibility.tenth_carry_profile r 12 (by decide))
  exact
    { eleventh_cases := choices
      ninth_eleventh_bound := upper.1
      eleventh_ninth_zero := a119
      eleventh_tenth_bound := z_bound
      eleventh_low_nine_zero := l119
      eleventh_high_eight_zero := h118
      eleventh_high_nine_zero := h119
      eleventh_high_ten_zero := h1110
      twelfth_ninth_zero := a129
      twelfth_tenth_balance := a1210_balance
      twelfth_tenth_bound := a1210_bound
      twelfth_low_nine_zero := carries12.1 }

/-- Two actual overlapping observed windows supply the existing seam and
right two-mode profile; the additional boundary remains explicit. -/
theorem observed_c1_right_eleventh_successors {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    RightEleventhProfile A L H := by
  have seam := Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity
    A L H r.base.current values.1 inlets.1
    r.base.shifted.base values.2 inlets.2
  have modes := Query22RightCarryFourteenExcluded.observed_right_carry_two_modes
    r values inlets one extra
  exact c1_right_eleventh_successors_core r extra seam one modes

/-- Projection used by the separate same-window C1 exclusion. -/
theorem observed_twelfth_ninth_zero {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    A 12 9=0 :=
  (observed_c1_right_eleventh_successors r values inlets one extra).twelfth_ninth_zero

#print axioms UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.c1_right_eleventh_successors_core
#print axioms UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.observed_c1_right_eleventh_successors
#print axioms UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors.observed_twelfth_ninth_zero
end UniformSixRelaxationProbe.Query22C1RightEleventhSuccessors
