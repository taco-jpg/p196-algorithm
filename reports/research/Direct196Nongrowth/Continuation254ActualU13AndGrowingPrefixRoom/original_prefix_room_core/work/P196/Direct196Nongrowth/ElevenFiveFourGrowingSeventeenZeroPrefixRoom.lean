import P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor

/- The exact r=6 retained F-prefix bounds the location of the same growing
   middle17/zero frame. The A=11 extension uses actual column equations only. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom
open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_avoids_nine_ten
    (f : Nat → Nat)
    (h0 : f 0=18) (h1 : f 1=7 ∨ f 1=16)
    (h2 : f 2=4 ∨ f 2=13) (h3 : f 3=5 ∨ f 3=14)
    (h4 : f 4=8 ∨ f 4=17) :
    ∀ j, j<5 → f j≠9 ∧ f j≠10 := by
  intro j hj
  have hCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem prefix_lower_five
    (f : Nat → Nat) (v : Nat)
    (hAvoid : ∀ j, j<5 → f j≠9 ∧ f j≠10)
    (h4 : f 4=8 ∨ f 4=17) (hSeven : f v=7) (hNine : f (v+1)=9) :
    5≤v := by
  have hFour : 4≤v := by
    apply Classical.byContradiction
    intro h
    exact (hAvoid (v+1) (by omega)).1 hNine
  have hNotFour : v≠4 := by
    intro hv
    rw [hv] at hSeven
    omega
  omega

private theorem reflected_upper_room
    (f : Nat → Nat) (F v : Nat) (hf : Admissible F f)
    (hInterior : v+2<F) (hTen : f (v+2)=10)
    (hAvoid : ∀ j, j<5 → f j≠9 ∧ f j≠10) :
    v+7<F := by
  have hReflection := hf.2.2.2.1 (v+2) hInterior
  have hTenReflected : f (F-1-(v+2))=10 := hReflection.symm.trans hTen
  have hFar : 5≤F-1-(v+2) := by
    apply Classical.byContradiction
    intro h
    exact (hAvoid (F-1-(v+2)) (by omega)).2 hTenReflected
  omega

private theorem prefix_lower_six
    (f : Nat → Nat) (v : Nat)
    (hFive : 5≤v) (h4 : f 4=8 ∨ f 4=17)
    (hPrevious : f (v-1)=4+9*carry f v) :
    6≤v := by
  apply Classical.byContradiction
  intro h
  have hv : v=5 := by omega
  subst v
  change f 4=4+9*carry f 5 at hPrevious
  omega

theorem growing_eleven_seventeen_zero_predecessor
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hEleven : a v=11)
    (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0) (hv0 : 0<v) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 ∧
    f (v-1)=4+9*carry f v ∧ backCarry f F (v-1)=carry f v := by
  obtain ⟨hSeven,hNine,hTen,hLowP,hLowS,hLowNext,hBackV,hBackP,hBackS⟩ :=
    growing_seventeen_zero_predecessor f a F A v hf hAF hfg hfa
      hRoom hSeventeen hZero
  let p := v-1
  have hpv : p+1=v := by dsimp [p]; omega
  have hv : v<F := by omega
  have hp : p<F := by omega
  have hvA : v<A := by omega
  have hMirror : F-v<F := by omega
  have hIndex : F-v=F-1-p := by omega
  have hDelayed : extended f F (F-v)=backOutput f F p := by
    rw [extended,if_pos hMirror]
    change output f (F-v)=output f (F-1-p)
    rw [hIndex]
  have hEmit := folded_emission_overflow f F v hv hfg
  change nextColumns f F v=output f v+extended f F (F-v) at hEmit
  rw [hfa v hvA,hEleven,hDelayed] at hEmit
  have hCurrent := column_equation f v
  rw [hLowP,hSeven] at hCurrent
  have hPreviousLow := column_equation f p
  have hPreviousBack := back_column_equation f F p hf.2.2.2.1 hp
  rw [hpv] at hPreviousLow hPreviousBack
  rw [hBackV] at hPreviousBack
  have hDigit := output_bounded f p
  have hLowBound := carry_bounded f F hf.2.2.1 v (Nat.le_of_lt hv)
  have hPreviousLowBound := carry_bounded f F hf.2.2.1 p (Nat.le_of_lt hp)
  have hPreviousBackBound := backCarry_bounded f F p hf.2.2.1
  have hPrevious : f p=4+9*carry f v ∧ backCarry f F p=carry f v := by
    omega
  change f (v-1)=4+9*carry f v ∧ backCarry f F (v-1)=carry f v at hPrevious
  exact ⟨hSeven,hNine,hTen,hLowP,hLowS,hLowNext,hBackV,hBackP,hBackS,
    hPrevious.1,hPrevious.2⟩

theorem growing_seventeen_zero_retained_prefix_room
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0)
    (hPrefix : f 0=18 ∧ (f 1=7 ∨ f 1=16) ∧ (f 2=4 ∨ f 2=13) ∧
      (f 3=5 ∨ f 3=14) ∧ (f 4=8 ∨ f 4=17)) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 ∧
    v+2<F ∧ 5≤v ∧ v+7<F ∧
    (a v=11 → 6≤v ∧ f (v-1)=4+9*carry f v ∧
      backCarry f F (v-1)=carry f v) := by
  obtain ⟨hSeven,hNine,hTen,hLowP,hLowS,hLowNext,hBackV,hBackP,hBackS⟩ :=
    growing_seventeen_zero_predecessor f a F A v hf hAF hfg hfa
      hRoom hSeventeen hZero
  obtain ⟨h0,h1,h2,h3,h4⟩ := hPrefix
  have hAvoid := prefix_avoids_nine_ten f h0 h1 h2 h3 h4
  have hFive := prefix_lower_five f v hAvoid h4 hSeven hNine
  have hZeroNext : nextColumns f F (v+2)=0 := (hfa (v+2) hRoom).trans hZero
  have hInterior : v+2<F :=
    (next_zero_overflow f F (v+2) hf.1 hfg (by omega) hZeroNext).2.1
  have hFar := reflected_upper_room f F v hf hInterior hTen hAvoid
  refine ⟨hSeven,hNine,hTen,hLowP,hLowS,hLowNext,hBackV,hBackP,hBackS,
    hInterior,hFive,hFar,?_⟩
  intro hEleven
  obtain ⟨_,_,_,_,_,_,_,_,_,hPrevious,hPreviousBack⟩ :=
    growing_eleven_seventeen_zero_predecessor f a F A v hf hAF hfg hfa
      hRoom hEleven hSeventeen hZero (by omega)
  exact ⟨prefix_lower_six f v hFive h4 hPrevious,hPrevious,hPreviousBack⟩

#print axioms growing_eleven_seventeen_zero_predecessor
#print axioms growing_seventeen_zero_retained_prefix_room
end P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom
