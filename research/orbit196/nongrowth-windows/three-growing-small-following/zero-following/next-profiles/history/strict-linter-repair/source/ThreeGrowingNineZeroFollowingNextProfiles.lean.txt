import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay
import P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME full26 zero arm has a distinct next-column phase. With only the
additional branch f(i+1)=0, its next d-column is 9 or 10. The full26 room
supplier derives i+2<L from the SAME low carries and end carry1.
All original26 binders remain literal. Accepted full26/ray dependencies are
reused through the zero-arm composition; no actual196/global claim is made.
The new arithmetic is detached into scalar carry lemmas.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_bit (q : Nat → Nat) (N j : Nat)
    (hq : Admissible N q) : backCarry q N j ≤ 1 :=
  carry_bounded q N hq.2.2.1 (N-j) (Nat.sub_le _ _)

private theorem low_bounds (q : Nat → Nat) (j : Nat) :
    10*carry q (j+1) ≤ q j+carry q j ∧
    q j+carry q j ≤ 10*carry q (j+1)+9 := by
  have he := column_equation q j
  have ho := output_bounded q j
  omega

private theorem back_bounds (q : Nat → Nat) (N j : Nat)
    (hq : Admissible N q) (hj : j<N) :
    10*backCarry q N j ≤ q j+backCarry q N (j+1) ∧
    q j+backCarry q N (j+1) ≤ 10*backCarry q N j+9 := by
  have he := back_column_equation q N j hq.2.2.2.1 hj
  have ho : backOutput q N j ≤ 9 := output_bounded q (N-1-j)
  omega

private theorem scalar_nine_back (b c : Nat)
    (_hb : b≤1) (hc : c≤1)
    (hLo : 10*b≤9+c) (hHi : 9+c≤10*b+9) : b=c := by
  omega

private theorem nine_back_step (q : Nat → Nat) (N j : Nat)
    (hq : Admissible N q) (hj : j<N) (hNine : q j=9) :
    backCarry q N j=backCarry q N (j+1) := by
  have hb := back_bounds q N j hq hj
  rw [hNine] at hb
  exact scalar_nine_back (backCarry q N j) (backCarry q N (j+1))
    (back_bit q N j hq) (back_bit q N (j+1) hq) hb.1 hb.2

private theorem growing_balance (q : Nat → Nat) (N j : Nat)
    (hq : Admissible N q) (hj0 : 0<j) (hj : j<N)
    (hGrow : carry q N=1) :
    nextColumns q N j+10*(carry q (j+1)+backCarry q N (j-1)) =
      q j+q (j-1)+carry q j+backCarry q N j := by
  have he := next_column_overflow_interior q N j hj0 hj hq.2.2.2.1 hGrow
  have hind : N-j+1=N-(j-1) := by omega
  rw [hind] at he
  exact he

private theorem index_ports (L i : Nat) (hRoom : i+2<L) :
    i<L ∧ i+1<L ∧ i+1<L+1 ∧ i+1<L+2 ∧
    i+2<L+1 ∧ i+2<L+2 ∧ 0<i+2 ∧
    (i+1)+1=i+2 ∧ (i+2)+1=i+3 ∧ (i+2)-1=i+1 := by
  omega

private theorem scalar_cancel_ten (x y c : Nat)
    (h : y+10*(c+1)=x+10) : y+10*c=x := by
  omega

private theorem scalar_zero_next_profiles
    (x y z w lf la le b c v : Nat)
    (hX : x≤18) (hB : b≤1) (hC : c≤1) (hV : v≤1)
    (hFLo : 10*lf≤x) (hFHi : x≤10*lf+9)
    (hFBack : 10*b≤x+c) (hABack : 10≤y+v)
    (hALo : 10*la≤y) (hAHi : y≤10*la+9)
    (hELo : 10*le≤z+1) (hEHi : z+1≤10*le+9)
    (hFA : y+10*lf=x+b) (hAE : z+10*la=y)
    (hED : w+10*le=z+10) :
    (x=9 ∧ y=9 ∧ z=9 ∧ w=9 ∧ b=0 ∧ lf=0 ∧ la=0 ∧ le=1) ∨
    (x=18 ∧ y=9 ∧ z=9 ∧ w=9 ∧ b=1 ∧ lf=1 ∧ la=0 ∧ le=1) ∨
    (x=9 ∧ y=10 ∧ z=0 ∧ w=10 ∧ b=1 ∧ lf=0 ∧ la=1 ∧ le=0) := by
  have hYCases : y=9 ∨ y=10 := by omega
  rcases hYCases with hY | hY
  · have hLA : la=0 := by omega
    have hZ : z=9 := by omega
    have hLE : le=1 := by omega
    have hW : w=9 := by omega
    have hBCases : b=0 ∨ b=1 := by omega
    rcases hBCases with hBZero | hBOne
    · exact Or.inl ⟨by omega,hY,hZ,hW,hBZero,by omega,hLA,hLE⟩
    · exact Or.inr (Or.inl ⟨by omega,hY,hZ,hW,hBOne,by omega,hLA,hLE⟩)
  · have hLA : la=1 := by omega
    have hZ : z=0 := by omega
    have hLE : le=0 := by omega
    have hW : w=10 := by omega
    exact Or.inr (Or.inr ⟨by omega,hY,hZ,hW,by omega,by omega,hLA,hLE⟩)

theorem three_growing_zero_following_next_profiles
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1)
    (hZero : f (i+1)=0) :
    d (i+1)=0 ∧ (d (i+2)=9 ∨ d (i+2)=10) ∧
    carry f (i+2)=0 ∧ carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    backCarry f L (i+1)=0 ∧
    backCarry a (L+1) (i+2)=1 ∧ backCarry e (L+2) (i+2)=0 ∧
    ((f (i+2)=9 ∧ a (i+2)=9 ∧ e (i+2)=9 ∧ d (i+2)=9 ∧
      backCarry f L (i+2)=0 ∧ carry f (i+3)=0 ∧
      carry a (i+3)=0 ∧ carry e (i+3)=1) ∨
     (f (i+2)=18 ∧ a (i+2)=9 ∧ e (i+2)=9 ∧ d (i+2)=9 ∧
      backCarry f L (i+2)=1 ∧ carry f (i+3)=1 ∧
      carry a (i+3)=0 ∧ carry e (i+3)=1) ∨
     (f (i+2)=9 ∧ a (i+2)=10 ∧ e (i+2)=0 ∧ d (i+2)=10 ∧
      backCarry f L (i+2)=1 ∧ carry f (i+3)=0 ∧
      carry a (i+3)=1 ∧ carry e (i+3)=0)) := by
  have hFurtherRoom : i+2<L :=
    (P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRoom.three_growing_nine_small_following_low_carries_and_room
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall).2.2
  have hBase := P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
    hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  rcases hBase.2.1 hZero with
    ⟨hAi,hEi,hANext,hENext,_hDBack,hFBack,_hABack,hABackNext⟩
  have hRay := P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowingRay.three_growing_nine_small_following_zero_iff
    f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
    hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  have hDZero : d (i+1)=0 := hRay.1.mp hZero
  have hEBackNext : backCarry e (L+2) (i+1)=0 := hRay.2.2 hZero
  rcases index_ports L i hFurtherRoom with
    ⟨hIL,_hJL,hJA,hJE,hTA,hTE,hTPos,_hJSucc,hTSucc,hTPred⟩
  have hFJ : carry f (i+1)=0 := by
    change (f i+carry f i)/10=0
    rw [hFi,hFLow]
  have hAJ : carry a (i+1)=0 := by
    change (a i+carry a i)/10=0
    rw [hAi,hALow]
  have hEJ : carry e (i+1)=1 := by
    change (e i+carry e i)/10=1
    rw [hEi,hELow]
  have hFT : carry f (i+2)=0 := by
    change (f (i+1)+carry f (i+1))/10=0
    rw [hZero,hFJ]
  have hAT : carry a (i+2)=0 := by
    change (a (i+1)+carry a (i+1))/10=0
    rw [hANext,hAJ]
  have hET : carry e (i+2)=1 := by
    change (e (i+1)+carry e (i+1))/10=1
    rw [hENext,hEJ]
  have hFBackJ : backCarry f L (i+1)=0 :=
    (nine_back_step f L i hf hIL hFi).symm.trans hFBack
  have hABackT : backCarry a (L+1) (i+2)=1 :=
    (nine_back_step a (L+1) (i+1) ha hJA hANext).symm.trans hABackNext
  have hEBackT : backCarry e (L+2) (i+2)=0 :=
    (nine_back_step e (L+2) (i+1) he hJE hENext).symm.trans hEBackNext
  have hFL : 10*carry f (i+3)≤f (i+2) ∧
      f (i+2)≤10*carry f (i+3)+9 := by
    simpa only [hTSucc,hFT,Nat.add_zero] using (low_bounds f (i+2))
  have hAL : 10*carry a (i+3)≤a (i+2) ∧
      a (i+2)≤10*carry a (i+3)+9 := by
    simpa only [hTSucc,hAT,Nat.add_zero] using (low_bounds a (i+2))
  have hEL : 10*carry e (i+3)≤e (i+2)+1 ∧
      e (i+2)+1≤10*carry e (i+3)+9 := by
    simpa only [hTSucc,hET] using (low_bounds e (i+2))
  have hFBL : 10*backCarry f L (i+2)≤f (i+2)+backCarry f L (i+3) := by
    simpa only [hTSucc] using (back_bounds f L (i+2) hf hFurtherRoom).1
  have hABL : 10≤a (i+2)+backCarry a (L+1) (i+3) := by
    simpa only [hTSucc,hABackT,Nat.mul_one] using
      (back_bounds a (L+1) (i+2) ha hTA).1
  have hFMap := growing_balance f L (i+2) hf hTPos hFurtherRoom hFG
  rw [hFA (i+2) hFurtherRoom] at hFMap
  simp only [hTSucc,hTPred,hZero,hFT,hFBackJ,Nat.add_zero] at hFMap
  have hAMap := growing_balance a (L+1) (i+2) ha hTPos hTA hAG
  rw [hAE (i+2) hTA] at hAMap
  simp only [hTSucc,hTPred,hANext,hAT,hABackNext,hABackT,
    Nat.add_zero,Nat.add_assoc] at hAMap
  have hAMapReduced : e (i+2)+10*carry a (i+3)=a (i+2) :=
    scalar_cancel_ten (a (i+2)) (e (i+2)) (carry a (i+3)) hAMap
  have hEMap := growing_balance e (L+2) (i+2) he hTPos hTE hEG
  rw [hED (i+2) hTE] at hEMap
  simp only [hTSucc,hTPred,hENext,hET,hEBackNext,hEBackT,
    Nat.add_zero,Nat.add_assoc] at hEMap
  have hProfiles := scalar_zero_next_profiles
    (f (i+2)) (a (i+2)) (e (i+2)) (d (i+2))
    (carry f (i+3)) (carry a (i+3)) (carry e (i+3))
    (backCarry f L (i+2)) (backCarry f L (i+3))
    (backCarry a (L+1) (i+3))
    (hf.2.2.1 (i+2) hFurtherRoom)
    (back_bit f L (i+2) hf) (back_bit f L (i+3) hf)
    (back_bit a (L+1) (i+3) ha)
    hFL.1 hFL.2 hFBL hABL hAL.1 hAL.2 hEL.1 hEL.2
    hFMap hAMapReduced hEMap
  have hDNext : d (i+2)=9 ∨ d (i+2)=10 := by
    rcases hProfiles with hP | hP | hP
    · exact Or.inl hP.2.2.2.1
    · exact Or.inl hP.2.2.2.1
    · exact Or.inr hP.2.2.2.1
  exact ⟨hDZero,hDNext,hFT,hAT,hET,hFBackJ,hABackT,hEBackT,hProfiles⟩

#print axioms three_growing_zero_following_next_profiles

end P196.Direct196Nongrowth.ThreeGrowingNineZeroFollowingNextProfiles
