import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

/- The original paired stop is retained. Its actual reflected T cut
   excludes the third-carry boundary using the leading digits 1, 7, 15. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q i + carry q (L-(i+1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

private theorem prefix_one_seven_t_carry_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 2≤L) (hU0 : carry u L=0) (hZero : u 0=1) (hOne : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hBack0 := carry_bounded u L hu.2.2.1 (L-(0+1)) (Nat.sub_le L (0+1))
  have hBack1 := carry_bounded u L hu.2.2.1 (L-(1+1)) (Nat.sub_le L (1+1))
  have hULow1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hZero]
  have hEmission0 := ng_emission u L 0 hu (by omega) hU0
  have hEmission1 := ng_emission u L 1 hu (by omega) hU0
  rw [hZero] at hEmission0
  rw [hOne,hULow1] at hEmission1
  have hTBounds0 : 2≤T 0 ∧ T 0≤3 := by
    change T 0=(1+0)%10+(1+carry u (L-(0+1)))%10 at hEmission0
    omega
  have hTBounds1 : 14≤T 1 ∧ T 1≤15 := by
    change T 1=(7+0)%10+(7+carry u (L-(1+1)))%10 at hEmission1
    omega
  have hTLow1 : carry T 1=0 := by
    change (T 0+0)/10=0
    omega
  change (T 1+carry T 1)/10=1
  rw [hTLow1]
  omega

private theorem prefix_one_seven_fifteen_t_carry_three
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 3≤L) (hU0 : carry u L=0)
    (hZero : u 0=1) (hOne : u 1=7) (hTwo : u 2=15) :
    carry (nextColumns u L) 3=1 := by
  let T := nextColumns u L
  have hTTwo : carry T 2=1 :=
    prefix_one_seven_t_carry_two u L hu (by omega) hU0 hZero hOne
  have hULowOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hZero]
  have hULowTwo : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hOne,hULowOne]
  have hInner : carry u (L-(2+1))≤1 :=
    carry_bounded u L hu.2.2.1 (L-(2+1)) (Nat.sub_le L (2+1))
  have hEmission := ng_emission u L 2 hu (by omega) hU0
  rw [hTwo,hULowTwo] at hEmission
  have hTBounds : 10≤T 2 ∧ T 2≤11 := by
    change T 2=(15+0)%10+(15+carry u (L-(2+1)))%10 at hEmission
    omega
  change (T 2+carry T 2)/10=1
  rw [hTTwo]
  omega

private theorem third_carry_excludes_back_boundary
    (T : Nat → Nat) (E L p : Nat)
    (hEL : L=E+1) (hRoom : p+1<E)
    (hTThree : carry T 3=1) (hBack : carry T (L-p)=0) :
    p+2<E := by
  have hUnequal : p+2≠E := by
    intro hEqual
    have hIndex : L-p=3 := by omega
    have hZero : carry T 3=0 := by
      rw [hIndex] at hBack
      exact hBack
    exact Nat.one_ne_zero (hTThree.symm.trans hZero)
  omega

theorem paired_stop_two_successors_below_ancestor
    (e u : Nat → Nat) (E L k selected pairCount : Nat)
    (hu : Admissible L u) (hL : 3≤L)
    (hU0 : carry u L=0) (hEL : L=E+1)
    (hZero : u 0=1) (hOne : u 1=7) (hTwo : u 2=15)
    (hStop : MirroredPairedStop e u E L k selected pairCount) :
    MirroredPairedStop e u E L k selected pairCount ∧
    (k+2*pairCount+1)+2<E := by
  let p := k+2*pairCount+1
  have hTThree : carry (nextColumns u L) 3=1 :=
    prefix_one_seven_fifteen_t_carry_three u L hu hL hU0 hZero hOne hTwo
  have hFrame := hStop.1
  obtain ⟨_hPrevious,_hELow,_hUL,_hUB,_hTL,hTB,_hRL,_hRB⟩ := hFrame
  have hBack : carry (nextColumns u L) (L-p)=0 := hTB
  have hRoom : p+1<E := hStop.2.2.1
  exact ⟨hStop,third_carry_excludes_back_boundary
    (nextColumns u L) E L p hEL hRoom hTThree hBack⟩

end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedStopThreeRoom
