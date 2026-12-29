import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly
import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroReturn

/-! Intersect the actual M13 zero-arm forward rows with the retained return.
The coefficient-ten middle is excluded. The coefficient-nine middle forces
the adjacent depth-eleven nine plateau on the same arrays. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau
open Query22ThirdObservedLapTenthRules Query22C0ThirteenZeroLateBridge
open Query22C0ThirteenZeroEarly Query22C0ThirteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem bounded_nine_odd (x e y : Nat)
    (bx : x≤12) (be : e≤1) (low : 1=(x+e)/10)
    (step : y=(x+e)%10+x%10) :
    (x=9 ∧ e=1 ∧ y=9) ∨ (10≤x ∧ y≤5) := by
  have lower : 9≤x := by omega
  by_cases nine : x=9
  · have one : e=1 := by omega
    have next : y=9 := by simpa only [nine,one] using step
    exact Or.inl ⟨nine,one,next⟩
  · have large : 10≤x := by omega
    have remL : (x+e)%10+10=x+e := by omega
    have remH : x%10+10=x := by omega
    exact Or.inr ⟨large,by omega⟩

private theorem ten_middle_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : ThirteenZeroReturnProfile A L H)
    (early : TenEarlyRows A L) (ten : A 19 9=10) : False := by
  have selected : L 19 9=0 ∧ A 20 9=0 := by
    rcases p.original.middle with nine | other
    · have contrary := nine.1
      omega
    · exact ⟨other.2.1,other.2.2.1⟩
  have l199 : L 19 9=0 := selected.1
  have a209 : A 20 9=0 := selected.2
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have bit209 := (r.bounds 20 (by decide) 9).2.1
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=1 := by
    simpa only [early.coefficient1810,p.original.original.high189] using high1810
  have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1810 : (17+L 18 10)%10=7+L 18 10 := by omega
  have lower1910 : 7≤A 19 10 := by
    rw [early.coefficient1810,h1810,rem1810] at even1810
    omega
  have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have small1910 : A 19 10+L 19 10≤9 := by
    rw [l199] at low199
    omega
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=1 := by
    simpa only [ten,p.original.high198] using high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  have choices2010 : A 20 10=9 ∨ (15≤A 20 10 ∧ A 20 10≤18) := by
    by_cases nine : A 19 10=9
    · have zero : L 19 10=0 := by omega
      exact Or.inl (by simpa only [nine,zero,h199] using odd1910)
    · have remL : (A 19 10+L 19 10)%10=A 19 10+L 19 10 :=
        Nat.mod_eq_of_lt (by omega)
      have remH : (A 19 10+1)%10=A 19 10+1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [h199,remL,remH] at odd1910
      exact Or.inr ⟨by omega,by omega⟩
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=0 := by
    simpa only [a209,p.original.high208] using high209
  have low209 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have even209 : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
    r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
  have rem209 : L 20 9%10=L 20 9 := Nat.mod_eq_of_lt (by omega)
  have form219 : A 21 9=L 20 9+A 20 10%10 := by
    simpa only [a209,h209,Nat.zero_add,Nat.add_zero,rem209] using even209
  have lower219 : 6≤A 21 9 := by
    rcases choices2010 with nine | large
    · rw [nine] at form219
      omega
    · have one : L 20 9=1 := by omega
      have rem : A 20 10%10+10=A 20 10 := by omega
      omega
  rcases p.middle_options with zero | four
  · have value := zero.1
    omega
  · have value := four.1
    omega

structure ThirteenZeroNinePlateauProfile (A L H : Nat → Nat → Nat) : Prop where
  original : ThirteenZeroReturnProfile A L H
  coefficient217 : A 21 7=6
  coefficient209 : A 20 9=9
  inlet209 : L 20 9=1
  coefficient2010 : A 20 10=9
  inlet2010 : L 20 10=1
  coefficient1911 : A 19 11=9
  inlet1911 : L 19 11=1
  high1911 : H 19 11=0
  coefficient2011 : A 20 11=9
  inlet2011 : L 20 11=1
  high2011 : H 20 11=1

theorem thirteen_zero_nine_plateau_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : ThirteenZeroLateProfile A L H) : ThirteenZeroNinePlateauProfile A L H := by
  have returned := thirteen_zero_return_core r p
  have earlyCases := thirteen_zero_early_core r extra p
  have chosen : A 19 9=9 ∧ NineEarlyRows A L := by
    rcases earlyCases with nine | ten
    · exact nine
    · exact False.elim (ten_middle_excluded r returned ten.2 ten.1)
  have a199 : A 19 9=9 := chosen.1
  have early : NineEarlyRows A L := chosen.2
  have middle : L 19 9=1 ∧ A 20 9=9 ∧ L 20 9=1 := by
    rcases p.middle with nine | ten
    · exact ⟨nine.2.1,nine.2.2.1,nine.2.2.2.1⟩
    · have contrary := ten.1
      omega
  have l199 : L 19 9=1 := middle.1
  have a209 : A 20 9=9 := middle.2.1
  have l209 : L 20 9=1 := middle.2.2
  have bit1611 := (r.bounds 16 (by decide) 11).2.1
  have bit1711 := (r.bounds 17 (by decide) 11).2.1
  have bit1811 := (r.bounds 18 (by decide) 11).2.1
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have bit1910 := (r.bounds 19 (by decide) 10).2.1
  have bit2010 := (r.bounds 20 (by decide) 10).2.1
  have bit1911 := (r.bounds 19 (by decide) 11).2.1
  have bit2011 := (r.bounds 20 (by decide) 11).2.1

  have even1611 : A 17 11=(A 16 11+L 16 11)%10+(A 16 12+H 16 11)%10 :=
    extra.even11 16 (by decide) (by decide)
  have rem1611 : (12+L 16 11)%10=2+L 16 11 := by omega
  have upper1711 : A 17 11≤12 := by
    rw [early.coefficient1611,rem1611] at even1611
    have rem : (A 16 12+H 16 11)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have low1710 : L 17 10=(A 17 11+L 17 11)/10 := extra.low10 17 (by decide)
  have high1710 : H 17 10=(A 17 10+H 17 9)/10 :=
    r.high 17 (by decide) 10 (by decide) (by decide)
  have h1710 : H 17 10=0 := by
    simpa only [early.coefficient1710,p.original.high179] using high1710
  have odd1711 : A 18 11=(A 17 11+L 17 11)%10+(A 17 11+H 17 10)%10 :=
    extra.odd11 17 (by decide) (by decide)
  have choices1811 := bounded_nine_odd (A 17 11) (L 17 11) (A 18 11)
    upper1711 bit1711
    (by simpa only [early.inlet1710] using low1710)
    (by simpa only [h1710,Nat.add_zero] using odd1711)
  have high1810 : H 18 10=(A 18 10+H 18 9)/10 :=
    r.high 18 (by decide) 10 (by decide) (by decide)
  have h1810 : H 18 10=1 := by
    simpa only [early.coefficient1810,p.original.high189] using high1810
  have low1810 : L 18 10=(A 18 11+L 18 11)/10 := extra.low10 18 (by decide)
  have even1810 : A 19 10=(A 18 10+L 18 10)%10+(A 18 11+H 18 10)%10 :=
    r.even 18 (by decide) (by decide) 10 (by decide) (by decide)
  have rem1810 : (16+L 18 10)%10=6+L 18 10 := by omega
  have low199 : L 19 9=(A 19 10+L 19 10)/10 :=
    r.low 19 (by decide) 9 (by decide) (by decide)
  have lower1910 : 9≤A 19 10 := by rw [l199] at low199; omega
  have small1811 : A 18 11≤5 := by
    rcases choices1811 with nine | small
    · have value : A 18 11=9 := nine.2.2
      rw [early.coefficient1810,h1810,rem1810,value] at even1810
      omega
    · exact small.2
  have l1810 : L 18 10=0 := by omega
  have rem1811 : (A 18 11+1)%10=A 18 11+1 := Nat.mod_eq_of_lt (by omega)
  have form1910 : A 19 10=7+A 18 11 := by
    rw [early.coefficient1810,l1810,h1810,rem1811] at even1810
    omega
  have upper1910 : A 19 10≤12 := by omega
  have high199 : H 19 9=(A 19 9+H 19 8)/10 :=
    r.high 19 (by decide) 9 (by decide) (by decide)
  have h199 : H 19 9=0 := by simpa only [a199,p.high198] using high199
  have odd1910 : A 20 10=(A 19 10+L 19 10)%10+(A 19 10+H 19 9)%10 :=
    r.odd 19 (by decide) (by decide) 10 (by decide) (by decide)
  have choices2010 := bounded_nine_odd (A 19 10) (L 19 10) (A 20 10)
    upper1910 bit1910
    (by simpa only [l199] using low199)
    (by simpa only [h199,Nat.add_zero] using odd1910)
  have low209 : L 20 9=(A 20 10+L 20 10)/10 :=
    r.low 20 (by decide) 9 (by decide) (by decide)
  have lower2010 : 9≤A 20 10 := by rw [l209] at low209; omega
  have ports1910 : A 19 10=9 ∧ L 19 10=1 ∧ A 20 10=9 := by
    rcases choices2010 with nine | small
    · exact nine
    · omega
  have a1910 : A 19 10=9 := ports1910.1
  have l1910 : L 19 10=1 := ports1910.2.1
  have a2010 : A 20 10=9 := ports1910.2.2
  have l2010 : L 20 10=1 := by rw [l209,a2010] at low209; omega
  have a1811 : A 18 11=2 := by omega

  have high1811 : H 18 11=(A 18 11+H 18 10)/10 := extra.high11 18 (by decide)
  have h1811 : H 18 11=0 := by simpa only [a1811,h1810] using high1811
  have even1811 : A 19 11=(A 18 11+L 18 11)%10+(A 18 12+H 18 11)%10 :=
    extra.even11 18 (by decide) (by decide)
  have rem1811L : (2+L 18 11)%10=2+L 18 11 := Nat.mod_eq_of_lt (by omega)
  have upper1911 : A 19 11≤12 := by
    rw [a1811,h1811,Nat.add_zero,rem1811L] at even1811
    have rem : A 18 12%10<10 := Nat.mod_lt _ (by decide)
    omega
  have low1910 : L 19 10=(A 19 11+L 19 11)/10 := extra.low10 19 (by decide)
  have high1910 : H 19 10=(A 19 10+H 19 9)/10 :=
    r.high 19 (by decide) 10 (by decide) (by decide)
  have h1910 : H 19 10=0 := by simpa only [a1910,h199] using high1910
  have odd1911 : A 20 11=(A 19 11+L 19 11)%10+(A 19 11+H 19 10)%10 :=
    extra.odd11 19 (by decide) (by decide)
  have choices2011 := bounded_nine_odd (A 19 11) (L 19 11) (A 20 11)
    upper1911 bit1911
    (by simpa only [l1910] using low1910)
    (by simpa only [h1910,Nat.add_zero] using odd1911)
  have low2010 : L 20 10=(A 20 11+L 20 11)/10 := extra.low10 20 (by decide)
  have lower2011 : 9≤A 20 11 := by rw [l2010] at low2010; omega
  have ports1911 : A 19 11=9 ∧ L 19 11=1 ∧ A 20 11=9 := by
    rcases choices2011 with nine | small
    · exact nine
    · omega
  have a1911 : A 19 11=9 := ports1911.1
  have l1911 : L 19 11=1 := ports1911.2.1
  have a2011 : A 20 11=9 := ports1911.2.2
  have l2011 : L 20 11=1 := by rw [l2010,a2011] at low2010; omega
  have high1911 : H 19 11=(A 19 11+H 19 10)/10 := extra.high11 19 (by decide)
  have h1911 : H 19 11=0 := by simpa only [a1911,h1910] using high1911
  have high209 : H 20 9=(A 20 9+H 20 8)/10 :=
    r.high 20 (by decide) 9 (by decide) (by decide)
  have h209 : H 20 9=1 := by simpa only [a209,p.high208] using high209
  have high2010 : H 20 10=(A 20 10+H 20 9)/10 :=
    r.high 20 (by decide) 10 (by decide) (by decide)
  have h2010 : H 20 10=1 := by simpa only [a2010,h209] using high2010
  have high2011 : H 20 11=(A 20 11+H 20 10)/10 := extra.high11 20 (by decide)
  have h2011 : H 20 11=1 := by simpa only [a2011,h2010] using high2011
  have a217 : A 21 7=6 := by
    rcases p.original.modes with zero | one
    · rcases zero with ⟨_,_,_,_,value,_,_⟩
      exact value
    · have contrary := one.1
      have actual := p.zero_mode
      omega
  exact ⟨returned,a217,a209,l209,a2010,l2010,a1911,l1911,h1911,a2011,l2011,h2011⟩

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau.thirteen_zero_nine_plateau_core
end UniformSixRelaxationProbe.Query22C0ThirteenZeroNinePlateau
