import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Three SAME growing rows at adjacent columns with F-current9,D-current9,D-next at most1 force F-next0/1/9 and retain exact correlated A/E/D/back ports. This supplies the next high17 F11 obligation after the matched F10=9 join. All26 original point inputs are explicit; no global P196 assertion.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

/- The new arithmetic helpers receive scalar intervals only.  No actual row,
width, or carry witness is selected here. -/
private theorem scalar_indices (L i : Nat) (_hi : 0 < i) (_hRoom : i+1 < L) :
    i-1+1=i ∧ (i+1)-1=i ∧ i-1<L ∧ i-1<L+1 ∧ i-1<L+2 ∧
    i<L ∧ i<L+1 ∧ i<L+2 ∧ 0<i+1 ∧ i+1<L+1 ∧ i+1<L+2 := by
  omega

private theorem scalar_small_back_zero (x b c : Nat)
    (_hx : x ≤ 8) (_hc : c ≤ 1) (_h : 10*b ≤ x+c) : b=0 := by
  omega

private theorem scalar_low_nine_zero (c : Nat) (_h : 10*c ≤ 9) : c=0 := by
  omega

private theorem scalar_nine_reflected (b c : Nat)
    (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hlo : 10*b ≤ 9+c) (_hhi : 9+c ≤ 10*b+9) : b=c := by
  omega

private theorem scalar_drop_to_nine (x c : Nat) (_h : x+c ≤ 9) : x≤9 := by
  omega

private theorem scalar_reflected_one_lower (x c : Nat)
    (_hc : c ≤ 1) (_h : 10 ≤ x+c) : 9≤x := by
  omega

private theorem scalar_current (a e fBack aBack eBack aLow eLow : Nat)
    (_hFB : fBack≤1) (_hAB : aBack≤1) (_hEB : eBack≤1)
    (_hFA : a=9+fBack)
    (_hAL : 10*aLow≤a) (_hAU : a≤10*aLow+9)
    (_hAE : e+10*aLow=a+aBack)
    (_hEL : 10*eLow≤e) (_hEU : e≤10*eLow+9)
    (_hED : 9+10*eLow=e+8+eBack)
    (_hER : 10*eBack≤e+1) :
    (a=9 ∧ e=10 ∧ fBack=0 ∧ aBack=1 ∧ eBack=1 ∧ aLow=0 ∧ eLow=1) ∨
    (a=10 ∧ e=1 ∧ fBack=1 ∧ aBack=1 ∧ eBack=0 ∧ aLow=1 ∧ eLow=0) := by
  have hF : fBack=0 ∨ fBack=1 := by omega
  have hA : aBack=0 ∨ aBack=1 := by omega
  rcases hF with hF | hF <;> rcases hA with hA | hA <;> omega

private theorem scalar_following_zero_back (x a e d lf la le b : Nat)
    (_hx : x≤9) (_hFL : 10*lf≤x)
    (_hFA : a+10*lf=x+9)
    (_hAL : 10*la≤a) (_hAU : a≤10*la+9)
    (_hAE : e+10*(la+1)=a+9+1)
    (_hEL : 10*le≤e+1) (_hEU : e+1≤10*le+9)
    (_hED : d+10*(le+1)=e+10+1+b) (_hd : d≤1) :
    (x=0 ∧ a=9 ∧ e=9 ∧ d=b) ∨
    (x=1 ∧ a=10 ∧ e=0 ∧ d=1) := by
  have hlf : lf=0 := by omega
  have hA : a=x+9 := by omega
  by_cases hx : x=0
  · have hla : la=0 := by omega
    have hE : e=9 := by omega
    have hle : le=1 := by omega
    exact Or.inl ⟨hx, by omega, hE, by omega⟩
  · have hla : la=1 := by omega
    have hE : e≤8 := by omega
    have hle : le=0 := by omega
    have hX : x=1 := by omega
    exact Or.inr ⟨hX, by omega, by omega, by omega⟩

private theorem scalar_following_one_back (x a e d lf la le b c : Nat)
    (_hxLo : 9≤x) (_hxHi : x≤18)
    (_hFL : 10*lf≤x) (_hFU : x≤10*lf+9)
    (_hFA : a+10*(lf+1)=x+9+1)
    (_hAL : 10*la≤a+1) (_hAU : a+1≤10*la+9)
    (_hb : b≤1) (_hAR : 10*b≤a+1)
    (_hAE : e+10*(la+1)=a+10+1+b)
    (_hEL : 10*le≤e) (_hEU : e≤10*le+9)
    (_hED : d+10*le=e+1+c) (_hd : d≤1) :
    x=9 ∧ a=9 ∧ e=0 ∧ d=1 ∧ b=0 := by
  by_cases hx : x=9
  · have hlf : lf=0 := by omega
    have hA : a=9 := by omega
    have hla : la=1 := by omega
    have hE : e=b := by omega
    have hle : le=0 := by omega
    have hB : b=0 := by omega
    exact ⟨hx, hA, by omega, by omega, hB⟩
  · have hlf : lf=1 := by omega
    have hA : a≤8 := by omega
    have hB : b=0 := by omega
    have hla : la=0 := by omega
    have hE : e≤9 := by omega
    have hle : le=0 := by omega
    omega

theorem three_growing_nine_small_following
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1) :
    (f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9) ∧
    (f (i+1)=0 →
      a i=9 ∧ e i=10 ∧ a (i+1)=9 ∧ e (i+1)=9 ∧
      d (i+1)=backCarry e (L+2) (i+1) ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=1 →
      a i=9 ∧ e i=10 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=9 →
      a i=10 ∧ e i=1 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=1 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=0) := by
  rcases scalar_indices L i hi hRoom with
    ⟨hPred, hSuccPred, hPrevL, hPrevA, hPrevE, hIL, hIA, hIE, hNextPos, hNextA, hNextE⟩
  have hFPrevBounds := column_constraints f L (i-1) hf hPrevL
  rw [hPred] at hFPrevBounds
  have hFI := column_constraints f L i hf hIL
  have hFNext := column_constraints f L (i+1) hf hRoom
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAPrevBounds := column_constraints a (L+1) (i-1) ha hPrevA
  rw [hPred] at hAPrevBounds
  have hAI := column_constraints a (L+1) i ha hIA
  have hANext := column_constraints a (L+1) (i+1) ha hNextA
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEPrevBounds := column_constraints e (L+2) (i-1) he hPrevE
  rw [hPred] at hEPrevBounds
  have hEI := column_constraints e (L+2) i he hIE
  have hENext := column_constraints e (L+2) (i+1) he hNextE
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMapI := growing_balance f L i hf hi hIL hFG
  rw [hFA i hIL] at hFMapI
  have hFMapNext := growing_balance f L (i+1) hf hNextPos hRoom hFG
  rw [hFA (i+1) hRoom,hSuccPred] at hFMapNext
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMapNext
  have hAMapI := growing_balance a (L+1) i ha hi hIA hAG
  rw [hAE i hIA] at hAMapI
  have hAMapNext := growing_balance a (L+1) (i+1) ha hNextPos hNextA hAG
  rw [hAE (i+1) hNextA,hSuccPred] at hAMapNext
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMapNext
  have hEMapI := growing_balance e (L+2) i he hi hIE hEG
  rw [hED i hIE] at hEMapI
  have hEMapNext := growing_balance e (L+2) (i+1) he hNextPos hNextE hEG
  rw [hED (i+1) hNextE,hSuccPred] at hEMapNext
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMapNext
  have hFBackPrev : backCarry f L (i-1)=0 :=
    scalar_small_back_zero (f (i-1)) (backCarry f L (i-1)) (backCarry f L i)
      (by simpa only [hFPrev] using (Nat.zero_le 8))
      hFPrevBounds.2.2.2.2.1 hFPrevBounds.2.2.2.2.2.2.2.1
  have hABackPrev : backCarry a (L+1) (i-1)=0 :=
    scalar_small_back_zero (a (i-1)) (backCarry a (L+1) (i-1))
      (backCarry a (L+1) i)
      (by simpa only [hAPrev] using (Nat.zero_le 8))
      hAPrevBounds.2.2.2.2.1 hAPrevBounds.2.2.2.2.2.2.2.1
  have hEBackPrev : backCarry e (L+2) (i-1)=0 :=
    scalar_small_back_zero (e (i-1)) (backCarry e (L+2) (i-1))
      (backCarry e (L+2) i)
      (by simpa only [hEPrev] using (Nat.le_refl 8))
      hEPrevBounds.2.2.2.2.1 hEPrevBounds.2.2.2.2.2.2.2.1
  have hFLowNext : carry f (i+1)=0 :=
    scalar_low_nine_zero (carry f (i+1))
      (by simpa only [hFi, hFLow, Nat.add_zero] using hFI.2.2.2.2.2.1)
  have hFBackJoin : backCarry f L i=backCarry f L (i+1) :=
    scalar_nine_reflected (backCarry f L i) (backCarry f L (i+1))
      hFI.2.2.2.1 hFI.2.2.2.2.1
      (by simpa only [hFi] using hFI.2.2.2.2.2.2.2.1)
      (by simpa only [hFi] using hFI.2.2.2.2.2.2.2.2)
  have hCurrent := scalar_current (a i) (e i)
      (backCarry f L i) (backCarry a (L+1) i) (backCarry e (L+2) i)
      (carry a (i+1)) (carry e (i+1))
      hFI.2.2.2.1 hAI.2.2.2.1 hEI.2.2.2.1
      (by simpa only [hFi, hFPrev, hFLow, hFLowNext, hFBackPrev,
        Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hFMapI)
      (by simpa only [hALow, Nat.add_zero] using hAI.2.2.2.2.2.1)
      (by simpa only [hALow, Nat.add_zero] using hAI.2.2.2.2.2.2.1)
      (by simpa only [hAPrev, hALow, hABackPrev, Nat.add_zero] using hAMapI)
      (by simpa only [hELow, Nat.add_zero] using hEI.2.2.2.2.2.1)
      (by simpa only [hELow, Nat.add_zero] using hEI.2.2.2.2.2.2.1)
      (by simpa only [hDi, hEPrev, hELow, hEBackPrev, Nat.add_zero] using hEMapI)
      (Nat.le_trans hEI.2.2.2.2.2.2.2.1
        (Nat.add_le_add_left hEI.2.2.2.2.1 (e i)))
  rcases hCurrent with hNine | hTen
  · rcases hNine with ⟨hAi, hEi, hFB, hAB, hEB, hAL, hEL⟩
    have hFBNext : backCarry f L (i+1)=0 := hFBackJoin.symm.trans hFB
    have hABJoin : backCarry a (L+1) i=backCarry a (L+1) (i+1) :=
      scalar_nine_reflected (backCarry a (L+1) i) (backCarry a (L+1) (i+1))
        hAI.2.2.2.1 hAI.2.2.2.2.1
        (by simpa only [hAi] using hAI.2.2.2.2.2.2.2.1)
        (by simpa only [hAi] using hAI.2.2.2.2.2.2.2.2)
    have hABNext : backCarry a (L+1) (i+1)=1 := hABJoin.symm.trans hAB
    have hXBound : f (i+1)≤9 :=
      scalar_drop_to_nine (f (i+1)) (backCarry f L (i+2))
        (by simpa only [hFBNext, Nat.mul_zero, Nat.zero_add]
          using hFNext.2.2.2.2.2.2.2.2)
    have hFollowing := scalar_following_zero_back
      (f (i+1)) (a (i+1)) (e (i+1)) (d (i+1))
      (carry f (i+2)) (carry a (i+2)) (carry e (i+2))
      (backCarry e (L+2) (i+1)) hXBound
      (by simpa only [hFLowNext, Nat.add_zero] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFi, hFLowNext, hFB, hFBNext, Nat.add_zero] using hFMapNext)
      (by simpa only [hAL, Nat.add_zero] using hANext.2.2.2.2.2.1)
      (by simpa only [hAL, Nat.add_zero] using hANext.2.2.2.2.2.2.1)
      (by simpa only [hAi, hAL, hAB, hABNext, Nat.add_zero] using hAMapNext)
      (by simpa only [hEL] using hENext.2.2.2.2.2.1)
      (by simpa only [hEL] using hENext.2.2.2.2.2.2.1)
      (by simpa only [hEi, hEL, hEB] using hEMapNext) hSmall
    rcases hFollowing with hZero | hOne
    · rcases hZero with ⟨hX, hAN, hEN, hDN⟩
      refine ⟨Or.inl hX, ?_, ?_, ?_⟩
      · intro _hZero
        exact ⟨hAi, hEi, hAN, hEN, hDN, hFB, hAB, hABNext⟩
      · intro hOne
        exact False.elim ((by decide : (0:Nat)≠1) (hX.symm.trans hOne))
      · intro hNineNext
        exact False.elim ((by decide : (0:Nat)≠9) (hX.symm.trans hNineNext))
    · rcases hOne with ⟨hX, hAN, hEN, hDN⟩
      refine ⟨Or.inr (Or.inl hX), ?_, ?_, ?_⟩
      · intro hZero
        exact False.elim ((by decide : (1:Nat)≠0) (hX.symm.trans hZero))
      · intro _hOne
        exact ⟨hAi, hEi, hAN, hEN, hDN, hFB, hAB, hABNext⟩
      · intro hNineNext
        exact False.elim ((by decide : (1:Nat)≠9) (hX.symm.trans hNineNext))
  · rcases hTen with ⟨hAi, hEi, hFB, hAB, hEB, hAL, hEL⟩
    have hFBNext : backCarry f L (i+1)=1 := hFBackJoin.symm.trans hFB
    have hXLower : 9≤f (i+1) :=
      scalar_reflected_one_lower (f (i+1)) (backCarry f L (i+2))
        hFNext.2.2.2.2.1
        (by simpa only [hFBNext, Nat.mul_one] using hFNext.2.2.2.2.2.2.2.1)
    have hFollowing := scalar_following_one_back
      (f (i+1)) (a (i+1)) (e (i+1)) (d (i+1))
      (carry f (i+2)) (carry a (i+2)) (carry e (i+2))
      (backCarry a (L+1) (i+1)) (backCarry e (L+2) (i+1))
      hXLower hFNext.1
      (by simpa only [hFLowNext, Nat.add_zero] using hFNext.2.2.2.2.2.1)
      (by simpa only [hFLowNext, Nat.add_zero] using hFNext.2.2.2.2.2.2.1)
      (by simpa only [hFi, hFLowNext, hFB, hFBNext, Nat.add_zero] using hFMapNext)
      (by simpa only [hAL] using hANext.2.2.2.2.2.1)
      (by simpa only [hAL] using hANext.2.2.2.2.2.2.1)
      hANext.2.2.2.1
      (Nat.le_trans hANext.2.2.2.2.2.2.2.1
        (Nat.add_le_add_left hANext.2.2.2.2.1 (a (i+1))))
      (by simpa only [hAi, hAL, hAB] using hAMapNext)
      (by simpa only [hEL, Nat.add_zero] using hENext.2.2.2.2.2.1)
      (by simpa only [hEL, Nat.add_zero] using hENext.2.2.2.2.2.2.1)
      (by simpa only [hEi, hEL, hEB, Nat.add_zero] using hEMapNext) hSmall
    rcases hFollowing with ⟨hX, hAN, hEN, hDN, hABNext⟩
    refine ⟨Or.inr (Or.inr hX), ?_, ?_, ?_⟩
    · intro hZero
      exact False.elim ((by decide : (9:Nat)≠0) (hX.symm.trans hZero))
    · intro hOne
      exact False.elim ((by decide : (9:Nat)≠1) (hX.symm.trans hOne))
    · intro _hNineNext
      exact ⟨hAi, hEi, hAN, hEN, hDN, hFB, hAB, hABNext⟩


#print axioms three_growing_nine_small_following
end P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing
