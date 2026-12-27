import P196.UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement
import P196.UniformSixRelaxationProbe.Query22C0LaterTailPropagation

/-! Continue the surviving high-seven arm through the SAME shifted12 Ninth
profile. Every old Seven profile and actual carry is retained. The additional
depth-eleven laws remain explicit Boundary; no full shift24, low11 or
depth12 update law is assumed. These are necessary refinements only. -/
namespace UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement
open Query22ThirdObservedLapTenthRules
open Query22C0SevenEleventhRefinement
open Query22C0LaterTailPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure SevenLaterPorts (A L H : Nat → Nat → Nat) : Prop where
  high1211 : H 12 11=0
  row12 : A 13 11=1+L 12 11+(A 12 12)%10
  lower13 : 1≤A 13 11
  high1310 : H 13 10=0
  small13 : A 13 11+L 13 11≤9
  step13 : A 14 11=2*A 13 11+L 13 11
  lower14 : 2≤A 14 11
  low1410 : L 14 10=(A 14 11+L 14 11)/10
  high1410 : H 14 10=1
  step14 : A 15 10=L 14 10+(A 14 11+1)%10
  small15 : A 15 10+L 15 10≤9
  high159 : H 15 9=0
  step15 : A 16 10=2*A 15 10+L 15 10
  low169 : L 16 9=(A 16 10+L 16 10)/10

private theorem small_high (a u h : Nat) (small : a≤8) (bit : u≤1)
    (eqn : h=(a+u)/10) : h=0 := by omega

private theorem ten_high (u h : Nat) (bit : u≤1)
    (eqn : h=(10+u)/10) : h=1 := by omega

private theorem one_step (t q s : Nat) (bit : t≤1)
    (step : s=(1+t)%10+q%10) :
    s=1+t+q%10 ∧ 1≤s := by
  have first : (1+t)%10=1+t := Nat.mod_eq_of_lt (by omega)
  rw [first] at step
  exact ⟨step,by omega⟩

private theorem bounded_double (s e m : Nat) (small : s+e≤9)
    (step : m=(s+e)%10+s%10) : m=2*s+e := by
  have sumSmall : s+e<10 := by omega
  have sSmall : s<10 := by omega
  rw [Nat.mod_eq_of_lt sumSmall,Nat.mod_eq_of_lt sSmall] at step
  omega

/-- Propagate the established n=1 and Three-tail ports with actual same-array
laws. No unobserved later profile is introduced. -/
theorem seven_later_ports_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (original : RefinedSevenEleventhProfile A L) : SevenLaterPorts A L H := by
  rcases original.2 with ⟨_a,_l,_m,_g,b,_t,_q,_u,_j,_k,n⟩
  rcases original.1.2 with ⟨_l149,a1310,l1310,a1410,a159,l159⟩
  have a13 : A 13 10=5 := by simpa only [b,Nat.add_zero] using a1310
  have a14 : A 14 10=10 := by
    simpa only [b,Nat.mul_zero,Nat.add_zero] using a1410
  have a15 : A 15 9=6 := by
    simpa only [b,Nat.mul_zero,Nat.add_zero] using a159
  have high1211 : H 12 11=(A 12 11+H 12 10)/10 :=
    extra.high11 12 (by decide)
  have h1211 : H 12 11=0 :=
    small_high 1 (H 12 10) (H 12 11) (by decide)
      (r.bounds 12 (by decide) 10).2.2
      (by simpa only [n] using high1211)
  have even1211 : A 13 11=(A 12 11+L 12 11)%10+(A 12 12+H 12 11)%10 :=
    extra.even11 12 (by decide) (by decide)
  have row12 := one_step (L 12 11) (A 12 12) (A 13 11)
    (r.bounds 12 (by decide) 11).2.1
    (by simpa only [n,h1211,Nat.add_zero] using even1211)
  have high1310 : H 13 10=(A 13 10+H 13 9)/10 :=
    r.high 13 (by decide) 10 (by decide) (by decide)
  have h1310 : H 13 10=0 :=
    small_high 5 (H 13 9) (H 13 10) (by decide)
      (r.bounds 13 (by decide) 9).2.2
      (by simpa only [a13] using high1310)
  have low1310 : L 13 10=(A 13 11+L 13 11)/10 :=
    extra.low10 13 (by decide)
  have small13 : A 13 11+L 13 11≤9 := by
    rw [l1310] at low1310
    omega
  have odd1311 : A 14 11=(A 13 11+L 13 11)%10+(A 13 11+H 13 10)%10 :=
    extra.odd11 13 (by decide) (by decide)
  have step13 : A 14 11=2*A 13 11+L 13 11 :=
    bounded_double (A 13 11) (L 13 11) (A 14 11) small13
      (by simpa only [h1310,Nat.add_zero] using odd1311)
  have lower14 : 2≤A 14 11 := by
    have lower := row12.2
    omega
  have low1410 : L 14 10=(A 14 11+L 14 11)/10 :=
    extra.low10 14 (by decide)
  have high1410 : H 14 10=(A 14 10+H 14 9)/10 :=
    r.high 14 (by decide) 10 (by decide) (by decide)
  have h1410 : H 14 10=1 :=
    ten_high (H 14 9) (H 14 10) (r.bounds 14 (by decide) 9).2.2
      (by simpa only [a14] using high1410)
  have even1410 : A 15 10=(A 14 10+L 14 10)%10+(A 14 11+H 14 10)%10 :=
    r.even 14 (by decide) (by decide) 10 (by decide) (by decide)
  have first : (10+L 14 10)%10=L 14 10 := by
    have bit := (r.bounds 14 (by decide) 10).2.1
    omega
  have step14 : A 15 10=L 14 10+(A 14 11+1)%10 := by
    simpa only [a14,h1410,first] using even1410
  have low159 : L 15 9=(A 15 10+L 15 10)/10 :=
    r.low 15 (by decide) 9 (by decide) (by decide)
  have small15 : A 15 10+L 15 10≤9 := by
    rw [l159] at low159
    omega
  have high159 : H 15 9=(A 15 9+H 15 8)/10 :=
    r.high 15 (by decide) 9 (by decide) (by decide)
  have h159 : H 15 9=0 :=
    small_high 6 (H 15 8) (H 15 9) (by decide)
      (r.bounds 15 (by decide) 8).2.2
      (by simpa only [a15] using high159)
  have odd1510 : A 16 10=(A 15 10+L 15 10)%10+(A 15 10+H 15 9)%10 :=
    r.odd 15 (by decide) (by decide) 10 (by decide) (by decide)
  have step15 : A 16 10=2*A 15 10+L 15 10 :=
    bounded_double (A 15 10) (L 15 10) (A 16 10) small15
      (by simpa only [h159,Nat.add_zero] using odd1510)
  exact {
    high1211 := h1211
    row12 := row12.1
    lower13 := row12.2
    high1310 := h1310
    small13 := small13
    step13 := step13
    lower14 := lower14
    low1410 := low1410
    high1410 := h1410
    step14 := step14
    small15 := small15
    high159 := h159
    step15 := step15
    low169 := r.low 16 (by decide) 9 (by decide) (by decide) }

private theorem row_fourteen_preimages (m v k y : Nat) (bound : m≤18)
    (bit : v≤1) (low : k=(m+v)/10) (step : y=k+(m+1)%10) :
    (m≤8 ∧ k=0 ∧ y=m+1) ∨
    (m=9 ∧ k=v ∧ y=v) ∨
    (10≤m ∧ k=1 ∧ y+8=m) := by
  by_cases small : m≤8
  · have zero : k=0 := by omega
    have rem : (m+1)%10=m+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨small,zero,by omega⟩
  · by_cases nine : m=9
    · have same : k=v := by omega
      have value : y=v := by
        rw [nine] at step
        omega
      exact Or.inr (Or.inl ⟨nine,same,value⟩)
    · have large : 10≤m := by omega
      have one : k=1 := by omega
      have rem : (m+1)%10+10=m+1 := by omega
      exact Or.inr (Or.inr ⟨large,one,by omega⟩)

private theorem nonunit_preimage (m v k y : Nat) (bound : m≤18)
    (bit : v≤1) (low : k=(m+v)/10) (step : y=k+(m+1)%10)
    (large_y : 2≤y) : (m+1=y ∧ k=0) ∨ (m=y+8 ∧ k=1) := by
  rcases row_fourteen_preimages m v k y bound bit low step with
    ⟨_small,zero,value⟩ | ⟨_nine,_same,value⟩ | ⟨_large,one,value⟩
  · exact Or.inl ⟨value.symm,zero⟩
  · omega
  · exact Or.inr ⟨value.symm,one⟩

private theorem unit_preimage (m v k : Nat) (lower : 2≤m) (bound : m≤18)
    (bit : v≤1) (low : k=(m+v)/10) (step : 1=k+(m+1)%10) :
    m=9 ∧ k=1 ∧ v=1 := by
  rcases row_fourteen_preimages m v k 1 bound bit low step with
    ⟨_small,_zero,value⟩ | ⟨nine,same,value⟩ | ⟨large,_one,value⟩
  · omega
  · exact ⟨nine,by omega,value.symm⟩
  · omega

private theorem zero_one_later_modes (y f z d t q : Nat)
    (bitf : f≤1) (bitt : t≤1) (bound : z≤18)
    (double : z=2*y+f) (low : d=(z+t)/10)
    (next : q=2+d+(z+1)%10) (choice : q=5 ∨ q=6) :
    (y=1 ∧ d=0 ∧ z=2+f ∧ q=5+f) ∨
    (y=5 ∧ f=1 ∧ d=1 ∧ z=11 ∧ q=5) ∨
    (y=6 ∧ f=0 ∧ d=1 ∧ z=12 ∧ q=6) := by
  by_cases small : z≤8
  · have zero : d=0 := by omega
    have rem : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    exact Or.inl ⟨by omega,zero,by omega,by omega⟩
  · by_cases nine : z=9
    · have bitd : d≤1 := by omega
      rw [nine] at next
      omega
    · have large : 10≤z := by omega
      have one : d=1 := by omega
      have rem : (z+1)%10+10=z+1 := by omega
      rcases choice with five | six
      · exact Or.inr (Or.inl ⟨by omega,by omega,one,by omega,five⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega,one,by omega,six⟩)

def SevenZeroModes (A L : Nat → Nat → Nat) : Prop :=
  (A 14 11=3 ∨ A 14 11=12) ∧ A 15 10=4 ∧ L 15 10=1 ∧
  A 16 10=9 ∧ L 16 9=0 ∧ L 16 10=0 ∧ A 17 9=2

def SevenOneModes (A L : Nat → Nat → Nat) : Prop :=
  ((A 14 11=4 ∨ A 14 11=13) ∧ A 15 10=5 ∧ L 15 10=1 ∧
    A 16 10=11 ∧ L 16 9=1 ∧ A 17 9=5) ∨
  ((A 14 11=5 ∨ A 14 11=14) ∧ A 15 10=6 ∧ L 15 10=0 ∧
    A 16 10=12 ∧ L 16 9=1 ∧ A 17 9=6) ∨
  (A 14 11=9 ∧ L 14 10=1 ∧ L 14 11=1 ∧ A 15 10=1 ∧
    A 16 10=2+L 15 10 ∧ L 16 9=0 ∧ A 17 9=5+L 15 10)

def SevenLaterModes (A L : Nat → Nat → Nat) : Prop :=
  (L 18 8=0 ∧ SevenZeroModes A L) ∨
  (L 18 8=1 ∧ SevenOneModes A L)

structure SevenLaterIntersection (A L H : Nat → Nat → Nat) : Prop where
  original : RefinedSevenEleventhProfile A L
  ports : SevenLaterPorts A L H
  ninth : ShiftedNinth A L H
  modes : SevenLaterModes A L
  coefficient14 : A 14 11=3 ∨ A 14 11=4 ∨ A 14 11=5 ∨ A 14 11=9 ∨
    A 14 11=12 ∨ A 14 11=13 ∨ A 14 11=14

/-- Retain the complete valid shifted12 Ninth profile and all old Seven
ports while intersecting the two actual c=L(18,8) branches. -/
theorem seven_later_ninth_intersection_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (original : RefinedSevenEleventhProfile A L)
    (ports : SevenLaterPorts A L H) (full : ShiftedNinth A L H) :
    SevenLaterIntersection A L H := by
  have bzero : L 18 7=0 := original.2.2.2.2.2.1
  have next : A 17 9=2+L 16 9+(A 16 10+1)%10 := by
    simpa only [bzero,Nat.mul_zero,Nat.add_zero] using full.1.2.2.1
  have mbound := (r.bounds 14 (by decide) 11).1
  have vbit := (r.bounds 14 (by decide) 11).2.1
  have fbit := (r.bounds 15 (by decide) 10).2.1
  have tbit := (r.bounds 16 (by decide) 10).2.1
  have zbound := (r.bounds 16 (by decide) 10).1
  have doubled := ports.step15
  have low16 := ports.low169
  have kept := full
  have modes : SevenLaterModes A L := by
    rcases full.2.2 with ⟨_b,c,old⟩ | ⟨_b,c,old⟩ | ⟨b,_c,_old⟩ | ⟨b,_c,_old⟩
    · have dzero : L 16 9=0 := old.2.2.2.2.2.1
      have znine : A 16 10=9 := old.2.2.2.2.2.2.1
      have qtwo : A 17 9=2 := old.1
      have yfour : A 15 10=4 := by omega
      have fone : L 15 10=1 := by omega
      have tzero : L 16 10=0 := by omega
      have pre := nonunit_preimage (A 14 11) (L 14 11) (L 14 10) (A 15 10)
        mbound vbit ports.low1410 ports.step14 (by omega)
      have mm : A 14 11=3 ∨ A 14 11=12 := by
        rcases pre with ⟨eqn,_k⟩ | ⟨eqn,_k⟩ <;> omega
      exact Or.inl ⟨c,mm,yfour,fone,znine,dzero,tzero,qtwo⟩
    · have answer := zero_one_later_modes
        (A 15 10) (L 15 10) (A 16 10) (L 16 9) (L 16 10) (A 17 9)
        fbit tbit zbound doubled low16 next old.1
      rcases answer with ⟨yy,dd,zz,qq⟩ | ⟨yy,ff,dd,zz,qq⟩ | ⟨yy,ff,dd,zz,qq⟩
      · have pre := unit_preimage (A 14 11) (L 14 11) (L 14 10)
          ports.lower14 mbound vbit ports.low1410
          (by simpa only [yy] using ports.step14)
        exact Or.inr ⟨c,Or.inr (Or.inr ⟨pre.1,pre.2.1,pre.2.2,yy,zz,dd,qq⟩)⟩
      · have pre := nonunit_preimage (A 14 11) (L 14 11) (L 14 10) (A 15 10)
          mbound vbit ports.low1410 ports.step14 (by omega)
        have mm : A 14 11=4 ∨ A 14 11=13 := by
          rcases pre with ⟨eqn,_k⟩ | ⟨eqn,_k⟩ <;> omega
        exact Or.inr ⟨c,Or.inl ⟨mm,yy,ff,zz,dd,qq⟩⟩
      · have pre := nonunit_preimage (A 14 11) (L 14 11) (L 14 10) (A 15 10)
          mbound vbit ports.low1410 ports.step14 (by omega)
        have mm : A 14 11=5 ∨ A 14 11=14 := by
          rcases pre with ⟨eqn,_k⟩ | ⟨eqn,_k⟩ <;> omega
        exact Or.inr ⟨c,Or.inr (Or.inl ⟨mm,yy,ff,zz,dd,qq⟩)⟩
    · have bone : L 18 7=1 := b
      omega
    · have bone : L 18 7=1 := b
      omega
  have coefficient : A 14 11=3 ∨ A 14 11=4 ∨ A 14 11=5 ∨ A 14 11=9 ∨
      A 14 11=12 ∨ A 14 11=13 ∨ A 14 11=14 := by
    rcases modes with ⟨_c,mm,_rest⟩ | ⟨_c,rest⟩
    · omega
    · rcases rest with ⟨mm,_rest⟩ | ⟨mm,_rest⟩ | ⟨mm,_rest⟩ <;> omega
  exact ⟨original,ports,kept,modes,coefficient⟩

/-- The original observed input pair and full Seven profile remain intact. -/
theorem observed_c0_seven_later_ninth_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=7) (lf : L 9 10=1) :
    SelectedSevenEleventhProfile A L ∧ SevenLaterIntersection A L H := by
  have original := observed_c0_seven_eleventh_refinement r values inlets zero az lf extra
  have full : ShiftedNinth A L H :=
    Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
      r.base.shifted values.2 inlets.2
  have ports := seven_later_ports_core r extra original.2.2
  exact ⟨original,seven_later_ninth_intersection_core r original.2.2 ports full⟩

#print axioms UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement.seven_later_ports_core
#print axioms UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement.seven_later_ninth_intersection_core
#print axioms UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement.observed_c0_seven_later_ninth_refinement
end UniformSixRelaxationProbe.Query22C0SevenLaterNinthRefinement
