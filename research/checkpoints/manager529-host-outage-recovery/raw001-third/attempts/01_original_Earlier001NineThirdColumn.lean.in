import P196.Direct196Nongrowth.Earlier001SecondColumn

/-!
SOURCE_ONLY_UNCOMPILED.
Third-column necessary conditions for the SAME physical001 chain with
G head[10,9], arbitrary admissible tails and L>=3. The complete earlier001
second-column result is retained. The reflected index at this new column
is L-3, including the boundary L=3. No center or realizability assumption
is introduced. The two profile families contain15 and19 scalar cases.
-/
namespace P196.Direct196Nongrowth.Earlier001NineThirdColumn
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier001SecondColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Third coefficients a,b,c,z and next reflected carries h,k,j,
under the second-column family U1=4,V1=R1=9. -/
def FourThirdProfiles (a b c z h k j : Nat) : Prop :=
  k ≤ 1 ∧ j ≤ 1 ∧
  ((a=9 ∧ b=9 ∧ c=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=1) ∨
   (a=14 ∧ b=9 ∧ c=9 ∧ z=9 ∧ h=1 ∧ k=1 ∧ j=1) ∨
   (a=17 ∧ b=14 ∧ c=9 ∧ z=9 ∧ h=0 ∧ k=1 ∧ j=1) ∨
   (a=17 ∧ b=15 ∧ c=10+k ∧ z=k ∧ h=1) ∨
   (a=18 ∧ b=16 ∧ c=12+k ∧ z=2+k ∧ h=0) ∨
   (a=18 ∧ b=17 ∧ c=14+k ∧ z=4+k ∧ h=1))

/-- Third coefficients and next reflected carries under U1=7,V1=14,R1=9.
The second disjunct retains free j; the last four retain both k and j. -/
def SevenThirdProfiles (a b c z h k j : Nat) : Prop :=
  k ≤ 1 ∧ j ≤ 1 ∧
  ((a=7 ∧ b=14 ∧ c=9 ∧ z=9 ∧ h=0 ∧ k=0 ∧ j=1) ∨
   (a=7 ∧ b=14 ∧ c=10 ∧ z=0 ∧ h=0 ∧ k=1) ∨
   (a=7 ∧ b=15 ∧ c=11+k ∧ z=1+k ∧ h=1) ∨
   (a=8 ∧ b=16 ∧ c=13+k ∧ z=3+k ∧ h=0) ∨
   (a=8 ∧ b=17 ∧ c=15+k ∧ z=5+k ∧ h=1) ∨
   (a=9 ∧ b=18 ∧ c=17+k ∧ z=7+k ∧ h=0))

/-- Exact ordinary/reflected quotient equations and three third-column
emissions, on the original physical functions and width. -/
def ThirdEquations (u v r g : Nat → Nat) (L : Nat) : Prop :=
  carry u 2=0 ∧ carry r 2=0 ∧
  carry u 3=u 2/10 ∧
  carry v 3=(v 2+carry v 2)/10 ∧ carry r 3=r 2/10 ∧
  carry u (L-2)=(u 2+carry u (L-3))/10 ∧
  1=(v 2+carry v (L-3))/10 ∧
  1=(r 2+carry r (L-3))/10 ∧
  v 2+10*(carry u 3+carry u (L-2))=2*u 2+carry u (L-3) ∧
  r 2+10*(carry v 3+1)=2*v 2+carry v 2+carry v (L-3) ∧
  g 2+10*(carry r 3+1)=r 2+10

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem solve_sum (x y z : Nat) (he : x + y = z) : x = z - y := by omega

private theorem middle_zero_bound (b c k j : Nat)
    (hb : b ≤ 18) (hk : k ≤ 1) (hj : j ≤ 1)
    (hkOuter : 1 = (b + k) / 10)
    (hc : c + 10 * (b / 10 + 1) = 2 * b + k)
    (hjOuter : 1 = (c + j) / 10) :
    b = 9 ∨ b = 14 ∨ 15 ≤ b := by omega

private theorem middle_one_bound (b c k j : Nat)
    (hb : b ≤ 18) (hk : k ≤ 1) (hj : j ≤ 1)
    (hkOuter : 1 = (b + k) / 10)
    (hc : c + 10 * ((b + 1) / 10 + 1) = 2 * b + 1 + k)
    (hjOuter : 1 = (c + j) / 10) :
    14 ≤ b := by omega

private theorem four_input_profiles (a b h : Nat)
    (ha : a ≤ 18) (hh : h ≤ 1)
    (hRef : 1 = (a+h)/10)
    (hMap : b+10*(a/10+1)=2*a+h)
    (hb : b=9 ∨ b=14 ∨ 15≤b) :
    (a=9 ∧ b=9 ∧ h=1) ∨ (a=14 ∧ b=9 ∧ h=1) ∨
    (a=17 ∧ b=14 ∧ h=0) ∨ (a=17 ∧ b=15 ∧ h=1) ∨
    (a=18 ∧ b=16 ∧ h=0) ∨ (a=18 ∧ b=17 ∧ h=1) := by
  rcases bit_cases h hh with rfl | rfl <;> omega

private theorem seven_input_profiles (a b h : Nat)
    (ha : a ≤ 18) (hh : h ≤ 1)
    (hRef : 0 = (a+h)/10)
    (hMap : b+10*(a/10)=2*a+h) (hb : 14≤b) :
    (a=7 ∧ b=14 ∧ h=0) ∨ (a=7 ∧ b=15 ∧ h=1) ∨
    (a=8 ∧ b=16 ∧ h=0) ∨ (a=8 ∧ b=17 ∧ h=1) ∨
    (a=9 ∧ b=18 ∧ h=0) := by
  rcases bit_cases h hh with rfl | rfl <;> omega

private theorem third_g_bound (c z : Nat) (hc : c ≤ 18)
    (he : z+10*(c/10+1)=c+10) : z ≤ 9 := by omega

private theorem four_output_bound (z k : Nat) (hk : k ≤ 1)
    (hz : z=k ∨ z=2+k ∨ z=4+k) : z ≤ 5 := by omega

private theorem seven_output_bound (z k : Nat) (hk : k ≤ 1)
    (hz : z=0 ∨ z=1+k ∨ z=3+k ∨ z=5+k ∨ z=7+k) : z ≤ 8 := by omega

private theorem below_nine (z : Nat) (hz : z ≤ 8) : z ≠ 9 := by omega

private theorem third_room (L : Nat) (hL : 3 ≤ L) :
    2 ≤ L ∧ 2 < L ∧ L-1-2=L-3 ∧ L-2+1=L-1 := by omega

private theorem scalar_four_third (a b c z h k j : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (_hc : c ≤ 18)
    (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hURef : 1=(a+h)/10)
    (hUV : b+10*(a/10+1)=2*a+h)
    (hVRef : 1=(b+k)/10)
    (hVR : c+10*(b/10+1)=2*b+k)
    (hRRef : 1=(c+j)/10)
    (hG : z+10*(c/10+1)=c+10) :
    FourThirdProfiles a b c z h k j := by
  have hMiddle := middle_zero_bound b c k j hb hk hj hVRef hVR hRRef
  have hInputs := four_input_profiles a b h ha hh hURef hUV hMiddle
  have hkCases := bit_cases k hk
  have hjCases := bit_cases j hj
  have hcValue := solve_sum c (10*(b/10+1)) (2*b+k) hVR
  subst c
  have hzValue := solve_sum z
    (10*((2*b+k-10*(b/10+1))/10+1))
    (2*b+k-10*(b/10+1)+10) hG
  subst z
  rcases hInputs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases hkCases with rfl | rfl <;>
    rcases hjCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv]
      at hVRef hRRef <;>
    cases hVRef <;> cases hRRef <;> unfold FourThirdProfiles <;> decide

private theorem scalar_seven_third (a b c z h k j : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (_hc : c ≤ 18)
    (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hURef : 0=(a+h)/10)
    (hUV : b+10*(a/10)=2*a+h)
    (hVRef : 1=(b+k)/10)
    (hVR : c+10*((b+1)/10+1)=2*b+1+k)
    (hRRef : 1=(c+j)/10)
    (hG : z+10*(c/10+1)=c+10) :
    SevenThirdProfiles a b c z h k j := by
  have hMiddle := middle_one_bound b c k j hb hk hj hVRef hVR hRRef
  have hInputs := seven_input_profiles a b h ha hh hURef hUV hMiddle
  have hkCases := bit_cases k hk
  have hjCases := bit_cases j hj
  have hcValue := solve_sum c (10*((b+1)/10+1)) (2*b+1+k) hVR
  subst c
  have hzValue := solve_sum z
    (10*((2*b+1+k-10*((b+1)/10+1))/10+1))
    (2*b+1+k-10*((b+1)/10+1)+10) hG
  subst z
  rcases hInputs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases hkCases with rfl | rfl <;>
    rcases hjCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,Nat.reduceDiv]
      at hVRef hRRef <;>
    cases hVRef <;> cases hRRef <;> unfold SevenThirdProfiles <;> decide

private theorem four_bounds (a b c z h k j : Nat)
    (hP : FourThirdProfiles a b c z h k j) :
    (a=9 ∨ a=14 ∨ a=17 ∨ a=18) ∧ (z≤5 ∨ z=9) := by
  rcases hP with ⟨hk,_hj,hP⟩
  rcases hP with h0 | h1 | h2 | h3 | h4 | h5
  · exact ⟨Or.inl h0.1,Or.inr h0.2.2.2.1⟩
  · exact ⟨Or.inr (Or.inl h1.1),Or.inr h1.2.2.2.1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h2.1)),Or.inr h2.2.2.2.1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h3.1)),
      Or.inl (four_output_bound z k hk (Or.inl h3.2.2.2.1))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr h4.1)),
      Or.inl (four_output_bound z k hk (Or.inr (Or.inl h4.2.2.2.1)))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr h5.1)),
      Or.inl (four_output_bound z k hk (Or.inr (Or.inr h5.2.2.2.1)))⟩

private theorem seven_values (a b c z h k j : Nat)
    (hP : SevenThirdProfiles a b c z h k j) : a=7 ∨ a=8 ∨ a=9 := by
  rcases hP.2.2 with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl h0.1
  · exact Or.inl h1.1
  · exact Or.inl h2.1
  · exact Or.inr (Or.inl h3.1)
  · exact Or.inr (Or.inl h4.1)
  · exact Or.inr (Or.inr h5.1)

private theorem four_nine (a b c z h k j : Nat)
    (hP : FourThirdProfiles a b c z h k j) (hNine : z=9) :
    c=9 ∧ k=1 ∧ j=1 ∧
    ((a=9 ∧ b=9 ∧ h=1) ∨ (a=14 ∧ b=9 ∧ h=1) ∨
      (a=17 ∧ b=14 ∧ h=0)) := by
  rcases hP with ⟨hk,_hj,hP⟩
  rcases hP with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨ha,hb,hc,_hz,hh,hk,hj⟩
    exact ⟨hc,hk,hj,Or.inl ⟨ha,hb,hh⟩⟩
  · rcases h1 with ⟨ha,hb,hc,_hz,hh,hk,hj⟩
    exact ⟨hc,hk,hj,Or.inr (Or.inl ⟨ha,hb,hh⟩)⟩
  · rcases h2 with ⟨ha,hb,hc,_hz,hh,hk,hj⟩
    exact ⟨hc,hk,hj,Or.inr (Or.inr ⟨ha,hb,hh⟩)⟩
  · exact False.elim ((below_nine z
      (Nat.le_trans (four_output_bound z k hk (Or.inl h3.2.2.2.1))
        (by decide : 5≤8))) hNine)
  · exact False.elim ((below_nine z
      (Nat.le_trans (four_output_bound z k hk (Or.inr (Or.inl h4.2.2.2.1)))
        (by decide : 5≤8))) hNine)
  · exact False.elim ((below_nine z
      (Nat.le_trans (four_output_bound z k hk (Or.inr (Or.inr h5.2.2.2.1)))
        (by decide : 5≤8))) hNine)

private theorem seven_nine (a b c z h k j : Nat)
    (hP : SevenThirdProfiles a b c z h k j) (hNine : z=9) :
    a=7 ∧ b=14 ∧ c=9 ∧ h=0 ∧ k=0 ∧ j=1 := by
  rcases hP with ⟨hk,_hj,hP⟩
  rcases hP with h0 | h1 | h2 | h3 | h4 | h5
  · rcases h0 with ⟨ha,hb,hc,_hz,hh,hk,hj⟩
    exact ⟨ha,hb,hc,hh,hk,hj⟩
  · exact False.elim ((below_nine z
      (seven_output_bound z k hk (Or.inl h1.2.2.2.1))) hNine)
  · exact False.elim ((below_nine z
      (seven_output_bound z k hk (Or.inr (Or.inl h2.2.2.2.1)))) hNine)
  · exact False.elim ((below_nine z
      (seven_output_bound z k hk (Or.inr (Or.inr (Or.inl h3.2.2.2.1))))) hNine)
  · exact False.elim ((below_nine z
      (seven_output_bound z k hk (Or.inr (Or.inr (Or.inr (Or.inl h4.2.2.2.1)))))) hNine)
  · exact False.elim ((below_nine z
      (seven_output_bound z k hk (Or.inr (Or.inr (Or.inr (Or.inr h5.2.2.2.1)))))) hNine)

/-- Complete second-column result, exact third equations, and the two
correlated third-column families on arbitrary admissible physical tails. -/
theorem physical001_nine_third_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0=2)
    (hcU : carry u L=0)
    (hcV : carry (nextColumns u L) L=0)
    (hcR : carry (nextColumns (nextColumns u L) L) L=1)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) L 0=10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1=9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    (
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r g L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ g 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (g 2≤5 ∨ g 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change carry v L=0 at hcV
  change carry r L=1 at hcR
  change g 0=10 at hG0
  change g 1=9 at hG1
  have hRoom := third_room L hL
  have hFull := physical001_second_profiles u L hu hRoom.1 hu0 hcU hcV hcR hG0
  have hRetained := hFull
  rcases hFull with
    ⟨hv0,hr0,_huBackOne,_hvBackOne,hrBackOne,_hWU,_hWV,_hWR,hSecond⟩
  have hNine := nine_profile (u 1) (v 1) (r 1) (g 1)
    (carry u (L-2)) (carry v (L-2)) (carry r (L-2)) hSecond hG1
  rcases hNine with ⟨hrOne,hVRefOne,hRRefOne,hSecondCases⟩
  have hv : Admissible L v := by
    simpa only [nextWidth,hcU,if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth,hcV,if_true] using admissible_next v L hv
  have huLow : carry u 1=0 := by simp only [carry,hu0]
  have hvLow : carry v 1=0 := by simp only [carry,hv0]
  have hrLow : carry r 1=0 := by simp only [carry,hr0]
  have huTwo : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [huLow]
    rcases hSecondCases with hFour | hSeven
    · simp only [hFour.1,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [hSeven.1,Nat.reduceAdd,Nat.reduceDiv]
  have hrTwo : carry r 2=0 := by
    change (r 1+carry r 1)/10=0
    simp only [hrOne,hrLow,Nat.reduceAdd,Nat.reduceDiv]
  have huThree : carry u 3=u 2/10 := by
    change (u 2+carry u 2)/10=u 2/10
    rw [huTwo,Nat.add_zero]
  have hvThree : carry v 3=(v 2+carry v 2)/10 := by rfl
  have hrThree : carry r 3=r 2/10 := by
    change (r 2+carry r 2)/10=r 2/10
    rw [hrTwo,Nat.add_zero]
  have hURef : carry u (L-2)=(u 2+carry u (L-3))/10 := by
    simpa only [hRoom.2.2.1] using
      (folded_carry_transition u L 2 hRoom.2.1 hu.2.2.2.1).2
  have hVRef : 1=(v 2+carry v (L-3))/10 := by
    simpa only [hRoom.2.2.1,hVRefOne] using
      (folded_carry_transition v L 2 hRoom.2.1 hv.2.2.2.1).2
  have hRRef : 1=(r 2+carry r (L-3))/10 := by
    simpa only [hRoom.2.2.1,hRRefOne] using
      (folded_carry_transition r L 2 hRoom.2.1 hr.2.2.2.1).2
  have hUV : v 2+10*(carry u 3+carry u (L-2))=2*u 2+carry u (L-3) := by
    have he := next_column_no_overflow u L 2 hRoom.2.1 hu.2.2.2.1 hcU
    change v 2+10*(carry u 3+carry u (L-2))=
      2*u 2+carry u 2+carry u (L-1-2) at he
    simpa only [huTwo,hRoom.2.2.1,Nat.add_zero] using he
  have hVR : r 2+10*(carry v 3+1)=2*v 2+carry v 2+carry v (L-3) := by
    have he := next_column_no_overflow v L 2 hRoom.2.1 hv.2.2.2.1 hcV
    change r 2+10*(carry v 3+carry v (L-2))=
      2*v 2+carry v 2+carry v (L-1-2) at he
    simpa only [hVRefOne,hRoom.2.2.1] using he
  have hRG : g 2+10*(carry r 3+1)=r 2+10 := by
    have he := next_column_overflow_interior r L 2 (by decide) hRoom.2.1
      hr.2.2.2.1 hcR
    change g 2+10*(carry r 3+carry r (L-2+1))=
      r 2+r 1+carry r 2+carry r (L-2) at he
    simpa only [hRoom.2.2.2,hrBackOne,hrOne,hrTwo,hRRefOne,
      Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] using he
  have hRGDiv : g 2+10*(r 2/10+1)=r 2+10 := by
    simpa only [hrThree] using hRG
  have hEquations : ThirdEquations u v r g L :=
    ⟨huTwo,hrTwo,huThree,hvThree,hrThree,hURef,hVRef,hRRef,hUV,hVR,hRG⟩
  have huBound := hu.2.2.1 2 hRoom.2.1
  have hvBound := hv.2.2.1 2 hRoom.2.1
  have hrBound := hr.2.2.1 2 hRoom.2.1
  have hh := carry_bounded u L hu.2.2.1 (L-3) (Nat.sub_le L 3)
  have hk := carry_bounded v L hv.2.2.1 (L-3) (Nat.sub_le L 3)
  have hj := carry_bounded r L hr.2.2.1 (L-3) (Nat.sub_le L 3)
  have hGTwo := third_g_bound (r 2) (g 2) hrBound hRGDiv
  refine ⟨hRetained,hEquations,hrOne,hVRefOne,hRRefOne,hGTwo,?_⟩
  rcases hSecondCases with ⟨huOne,hvOne,hUBack⟩ | ⟨huOne,hvOne,hUBack⟩
  · have hvTwo : carry v 2=0 := by
      change (v 1+carry v 1)/10=0
      simp only [hvOne,hvLow,Nat.reduceAdd,Nat.reduceDiv]
    have hURef' : 1=(u 2+carry u (L-3))/10 := by
      simpa only [hUBack] using hURef
    have hUV' : v 2+10*(u 2/10+1)=2*u 2+carry u (L-3) := by
      simpa only [huThree,hUBack] using hUV
    have hVR' : r 2+10*(v 2/10+1)=2*v 2+carry v (L-3) := by
      simpa only [hvThree,hvTwo,Nat.add_zero] using hVR
    have hProfile := scalar_four_third (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3))
      huBound hvBound hrBound hh hk hj hURef' hUV' hVRef hVR' hRRef hRGDiv
    have hBounds := four_bounds (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) hProfile
    exact Or.inl ⟨huOne,hvOne,hvTwo,hUBack,hProfile,hBounds.1,hBounds.2⟩
  · have hvTwo : carry v 2=1 := by
      change (v 1+carry v 1)/10=1
      simp only [hvOne,hvLow,Nat.reduceAdd,Nat.reduceDiv]
    have hURef' : 0=(u 2+carry u (L-3))/10 := by
      simpa only [hUBack] using hURef
    have hUV' : v 2+10*(u 2/10)=2*u 2+carry u (L-3) := by
      simpa only [huThree,hUBack,Nat.add_zero] using hUV
    have hVR' : r 2+10*((v 2+1)/10+1)=2*v 2+1+carry v (L-3) := by
      simpa only [hvThree,hvTwo] using hVR
    have hProfile := scalar_seven_third (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3))
      huBound hvBound hrBound hh hk hj hURef' hUV' hVRef hVR' hRRef hRGDiv
    have hValues := seven_values (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) hProfile
    exact Or.inr ⟨huOne,hvOne,hvTwo,hUBack,hProfile,hValues⟩

/-- The whole third-column result plus its four exact G2=9 alternatives. -/
theorem physical001_nine_nine_third_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0=2)
    (hcU : carry u L=0)
    (hcV : carry (nextColumns u L) L=0)
    (hcR : carry (nextColumns (nextColumns u L) L) L=1)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) L 0=10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1=9)
    (hG2 : nextColumns (nextColumns (nextColumns u L) L) L 2=9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r g L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ g 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (g 2≤5 ∨ g 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (g 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9)))) ∧
    r 2=9 ∧ carry r (L-3)=1 ∧
    ((u 1=4 ∧ u 2=9 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=14 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=17 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=1) ∨
     (u 1=7 ∧ u 2=7 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=0)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change g 2=9 at hG2
  have hWhole := physical001_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG0 hG1
  have hRetained := hWhole
  rcases hWhole with
    ⟨_hParent,_hEquations,_hR1,_hVBack2,_hRBack2,_hBound,hCases⟩
  rcases hCases with hFour | hSeven
  · rcases hFour with ⟨hUOne,_hVOne,_hVLow,_hUBack,hProfile,_hUVals,_hZVals⟩
    obtain ⟨hR2,hK,hJ,hRows⟩ := four_nine (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) hProfile hG2
    refine ⟨hRetained,hR2,hJ,?_⟩
    rcases hRows with ⟨ha,hb,hh⟩ | ⟨ha,hb,hh⟩ | ⟨ha,hb,hh⟩
    · exact Or.inl ⟨hUOne,ha,hb,hh,hK⟩
    · exact Or.inr (Or.inl ⟨hUOne,ha,hb,hh,hK⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hUOne,ha,hb,hh,hK⟩))
  · rcases hSeven with ⟨hUOne,_hVOne,_hVLow,_hUBack,hProfile,_hUVals⟩
    obtain ⟨ha,hb,hR2,hh,hK,hJ⟩ := seven_nine (u 2) (v 2) (r 2) (g 2)
      (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) hProfile hG2
    exact ⟨hRetained,hR2,hJ,Or.inr (Or.inr (Or.inr ⟨hUOne,ha,hb,hh,hK⟩))⟩

#print axioms FourThirdProfiles
#print axioms SevenThirdProfiles
#print axioms ThirdEquations
#print axioms physical001_nine_third_profiles
#print axioms physical001_nine_nine_third_profiles
end P196.Direct196Nongrowth.Earlier001NineThirdColumn
