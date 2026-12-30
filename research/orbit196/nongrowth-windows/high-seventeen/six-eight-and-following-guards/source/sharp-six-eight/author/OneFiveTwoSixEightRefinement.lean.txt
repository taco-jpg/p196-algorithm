import P196.Direct196Nongrowth.OneFiveTwoNextPorts

/-!
SOURCE_ONLY_UNCOMPILED. Same full24 inputs now yield three necessary correlated six/seven/eight rows with exact next carries. The formerly listed F8/J17/C14/B9 alternative is already excluded by the local B reflected-carry bound; no realizability is claimed. The same full32 older frame additionally forces M18 和 next K>=8. Strict i+1<N 和 the full32 public type remain literal.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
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

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega


private theorem narrow_high_small_last_carry (b f bn bb : Nat)
    (_hB : b≤18) (_hBB : bb≤1) (_hLowLower : 10*bn≤b)
    (_hBackLower : 10≤b+bb) (_hF : f≤8)
    (_hMap : f+10*(bn+1)=2*b+bb) : bn=1 := by
  omega

private theorem narrow_six_seven_eight_profiles
    (k j c b f kn jn cn bn kb jb cb bb : Nat)
    (_hK : k≤9 ∧ kb≤1 ∧ 10*kn≤k+1 ∧ k+1≤10*kn+9 ∧ k+kb≤9)
    (_hJ : j≤18 ∧ jb≤1 ∧ 10*jn≤j ∧ j≤10*jn+9 ∧ 10≤j+jb ∧ j+jb≤19)
    (_hC : c≤18 ∧ cb≤1 ∧ 10*cn≤c ∧ c≤10*cn+9 ∧ 10≤c+cb ∧ c+cb≤19)
    (_hB : b≤18 ∧ bb≤1 ∧ 10*bn≤b ∧ b≤10*bn+9 ∧ 10≤b+bb ∧ b+bb≤19)
    (_hKMap : j+10*kn=2*k+1+kb)
    (_hJMap : c+10*(jn+1)=2*j+jb)
    (_hCMap : b+10*(cn+1)=2*c+cb)
    (_hBMap : f+10*(bn+1)=2*b+bb) 
    (_hProfiles : (k=4 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9) ∨
     (k=6 ∧ j=14 ∧ c=9 ∧ b=9 ∧ f=9) ∨
     (k=8 ∧ (j=17 ∨ j=18) ∧ 14≤c ∧ c≤17 ∧ 9≤b ∧ b≤15) ∨
     (k=9 ∧ j=9 ∧ c=9 ∧ b=9 ∧ f=9))
    (_hF : f=6 ∨ f=7 ∨ f=8) :
    k=8 ∧ kn=0 ∧ jn=1 ∧ cn=1 ∧
    ((f=6 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=0) ∨
     (f=7 ∧ j=18 ∧ c=16 ∧ b=13 ∧ bn=1 ∧ kb=1 ∧ jb=0 ∧ cb=1 ∧ bb=1) ∨
     (f=8 ∧ j=18 ∧ c=17 ∧ b=14 ∧ bn=1 ∧ kb=1 ∧ jb=1 ∧ cb=0 ∧ bb=0)) := by
  have hK : k=8 := by omega
  have hFBound : f≤8 := by
    rcases _hF with hSix | hSeven | hEight <;> omega
  have hBn := narrow_high_small_last_carry b f bn bb
    _hB.1 _hB.2.1 _hB.2.2.1 _hB.2.2.2.2.1 hFBound _hBMap
  rcases _hF with hSix | hSeven | hEight <;> omega

private theorem narrow_older_eighteen (m ml mn mb mbn : Nat)
    (_hMN : mn≤1) (_hMB : mb≤1) (_hMBN : mbn≤1)
    (_hPrevLow : 10*ml≤9) (_hPrevBack : 10≤9+mb)
    (_hBack : 10*mb≤m+mbn)
    (_hMap : 8+10*(mn+1)=m+9+ml+mb) :
    m=18 ∧ ml=0 ∧ mn=1 ∧ mb=1 := by
  omega

private theorem narrow_eighteen_output_lower (k out mb : Nat)
    (_hMap : k+10=out+18+mb) : 8≤k := by
  omega


theorem six_seven_eight_profiles
    (k j c b f : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c) (hb : Admissible L b)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0)
    (hCNG : carry c L=0) (hBNG : carry b L=0)
    (hKJ : nextColumns k L i=j i) (hJC : nextColumns j L i=c i)
    (hCB : nextColumns c L i=b i) (hBF : nextColumns b L i=f i)
    (hKBound : k i≤9)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0)
    (hBack : backCarry k L i=0 ∧ backCarry j L i=1 ∧
      backCarry c L i=1 ∧ backCarry b L i=1) 
    (hF : f i=6 ∨ f i=7 ∨ f i=8) :
    k i=8 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧
    ((f i=6 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=0 ∧ backCarry c L (i+1)=1 ∧ backCarry b L (i+1)=0) ∨
     (f i=7 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=0 ∧ backCarry c L (i+1)=1 ∧ backCarry b L (i+1)=1) ∨
     (f i=8 ∧ j i=18 ∧ c i=17 ∧ b i=14 ∧ carry b (i+1)=1 ∧ backCarry k L (i+1)=1 ∧ backCarry j L (i+1)=1 ∧ backCarry c L (i+1)=0 ∧ backCarry b L (i+1)=0)) := by
  have hProfiles := OneFiveTwoNextPorts.low_one_three_high_small_profiles k j c b f L i hk hj hc hb hi hKNG hJNG hCNG hBNG hKJ hJC hCB hBF hKBound hLow hBack
  have hK := column_constraints k L i hk hi
  have hJ := column_constraints j L i hj hi
  have hC := column_constraints c L i hc hi
  have hB := column_constraints b L i hb hi
  have hKMap := nongrowing_balance k L i hk hi hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j L i hj hi hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c L i hc hi hCNG
  rw [hCB] at hCMap
  have hBMap := nongrowing_balance b L i hb hi hBNG
  rw [hBF] at hBMap
  have hKN : j i+10*carry k (i+1)=2*k i+1+backCarry k L (i+1) := by
    simpa only [hLow.1,hBack.1,Nat.add_zero] using hKMap
  have hJN : c i+10*(carry j (i+1)+1)=2*j i+backCarry j L (i+1) := by
    simpa only [hLow.2.1,hBack.2.1,Nat.add_zero] using hJMap
  have hCN : b i+10*(carry c (i+1)+1)=2*c i+backCarry c L (i+1) := by
    simpa only [hLow.2.2.1,hBack.2.2.1,Nat.add_zero] using hCMap
  have hBN : f i+10*(carry b (i+1)+1)=2*b i+backCarry b L (i+1) := by
    simpa only [hLow.2.2.2,hBack.2.2.2,Nat.add_zero] using hBMap
  apply narrow_six_seven_eight_profiles (k i) (j i) (c i) (b i) (f i)
    (carry k (i+1)) (carry j (i+1)) (carry c (i+1)) (carry b (i+1))
    (backCarry k L (i+1)) (backCarry j L (i+1))
    (backCarry c L (i+1)) (backCarry b L (i+1))
  · refine ⟨hKBound,hK.2.2.2.2.1,?_,?_,?_⟩
    · simpa only [hLow.1] using hK.2.2.2.2.2.1
    · simpa only [hLow.1] using hK.2.2.2.2.2.2.1
    · simpa only [hBack.1,Nat.mul_zero,Nat.zero_add] using hK.2.2.2.2.2.2.2.2
  · refine ⟨hJ.1,hJ.2.2.2.2.1,?_,?_,?_,?_⟩
    · simpa only [hLow.2.1,Nat.add_zero] using hJ.2.2.2.2.2.1
    · simpa only [hLow.2.1,Nat.add_zero] using hJ.2.2.2.2.2.2.1
    · simpa only [hBack.2.1,Nat.mul_one] using hJ.2.2.2.2.2.2.2.1
    · simpa only [hBack.2.1,Nat.mul_one] using hJ.2.2.2.2.2.2.2.2
  · refine ⟨hC.1,hC.2.2.2.2.1,?_,?_,?_,?_⟩
    · simpa only [hLow.2.2.1,Nat.add_zero] using hC.2.2.2.2.2.1
    · simpa only [hLow.2.2.1,Nat.add_zero] using hC.2.2.2.2.2.2.1
    · simpa only [hBack.2.2.1,Nat.mul_one] using hC.2.2.2.2.2.2.2.1
    · simpa only [hBack.2.2.1,Nat.mul_one] using hC.2.2.2.2.2.2.2.2
  · refine ⟨hB.1,hB.2.2.2.2.1,?_,?_,?_,?_⟩
    · simpa only [hLow.2.2.2,Nat.add_zero] using hB.2.2.2.2.2.1
    · simpa only [hLow.2.2.2,Nat.add_zero] using hB.2.2.2.2.2.2.1
    · simpa only [hBack.2.2.2,Nat.mul_one] using hB.2.2.2.2.2.2.2.1
    · simpa only [hBack.2.2.2,Nat.mul_one] using hB.2.2.2.2.2.2.2.2
  · exact hKN
  · exact hJN
  · exact hCN
  · exact hBN
  · exact hProfiles.2
  · exact hF


theorem six_seven_eight_older_profiles
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi0 : 0<i) (hRoom : i+1<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hKBound : k i≤9)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hMPrev : m (i-1)=9) (hMLPrev : carry m (i-1)=0)
    (hMBPrev : backCarry m N (i-1)=1)
    (hF : f i=6 ∨ f i=7 ∨ f i=8) :
    m i=18 ∧ carry m i=0 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧
    8≤k (i+1) ∧ k i=8 ∧ carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=1 ∧
    backCarry k (N+1) (i+1)=1 ∧
    ((f i=6 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=0) ∨
     (f i=7 ∧ j i=18 ∧ c i=16 ∧ b i=13 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1) ∨
     (f i=8 ∧ j i=18 ∧ c i=17 ∧ b i=14 ∧ carry b (i+1)=1 ∧ backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=0 ∧ backCarry b (N+1) (i+1)=0)) := by
  have hi : i<N := Nat.lt_trans (Nat.lt_succ_self i) hRoom
  have hiL : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hPrevSucc : i-1+1=i := Nat.sub_add_cancel hi0
  have hMP := column_constraints m N (i-1) hm
    (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi)
  rw [hPrevSucc] at hMP
  have hMC := column_constraints m N i hm hi
  have hPrevLow : 10*carry m i≤9 := by
    simpa only [hMPrev,hMLPrev,Nat.add_zero] using hMP.2.2.2.2.2.1
  have hPrevBack : 10≤9+backCarry m N i := by
    simpa only [hMPrev,hMBPrev,Nat.mul_one] using hMP.2.2.2.2.2.2.2.1
  have hBase := six_seven_eight_profiles k j c b f (N+1) i hk hj hc hb hiL
    hKNG hJNG hCNG hBNG (hKJ i hiL) hJC hCB hBF hKBound hLow hBack hF
  have hG := growing_balance m N i hm hi0 hi hMG
  rw [hMK i hi] at hG
  have hGN : 8+10*(carry m (i+1)+1)=m i+9+carry m i+backCarry m N i := by
    simpa only [hBase.1,hMPrev,hMBPrev] using hG
  have hMS := narrow_older_eighteen (m i) (carry m i) (carry m (i+1))
    (backCarry m N i) (backCarry m N (i+1))
    hMC.2.2.1 hMC.2.2.2.1 hMC.2.2.2.2.1 hPrevLow hPrevBack
    hMC.2.2.2.2.2.2.2.1 hGN
  have hGNext := growth_identity m N (i+1) hm hMG (Nat.zero_lt_succ i) hRoom
  rw [hMK (i+1) hRoom] at hGNext
  change k (i+1)+10*backCarry m N i=
    output m (i+1)+m i+backCarry m N (i+1) at hGNext
  have hGNextN : k (i+1)+10=output m (i+1)+18+backCarry m N (i+1) := by
    simpa only [hMS.1,hMS.2.2.2,Nat.mul_one] using hGNext
  have hLower := narrow_eighteen_output_lower (k (i+1))
    (output m (i+1)) (backCarry m N (i+1)) hGNextN
  have hRows := hBase.2.2.2.2
  have hKBack : backCarry k (N+1) (i+1)=1 := by
    rcases hRows with hSix | hSeven | hEight
    · exact hSix.2.2.2.2.2.1
    · exact hSeven.2.2.2.2.2.1
    · exact hEight.2.2.2.2.2.1
  exact ⟨hMS.1,hMS.2.1,hMS.2.2.1,hMS.2.2.2,hLower,
    hBase.1,hBase.2.1,hBase.2.2.1,hBase.2.2.2.1,hKBack,hRows⟩

#print axioms six_seven_eight_profiles
#print axioms six_seven_eight_older_profiles
end P196.Direct196Nongrowth.OneFiveTwoSixEightRefinement
