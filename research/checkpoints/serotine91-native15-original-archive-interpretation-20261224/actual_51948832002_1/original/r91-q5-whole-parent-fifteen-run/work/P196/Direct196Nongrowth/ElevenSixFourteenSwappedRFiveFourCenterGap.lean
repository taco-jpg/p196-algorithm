import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing

namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem even_six_boundary_impossible
    (q : Nat → Nat) (L m k : Nat)
    (hq : Admissible L q) (hkm : k=m+1) (hL : L=2*k)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hqm : q m=6) (hQLm : carry q m=0)
    (hSL : carry (nextColumns q L) k=1)
    (hZL : carry (nextColumns (nextColumns q L) (L+1)) k=0)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k≤9) :
    False := by
  subst L
  let S := nextColumns q (2*k)
  let Z := nextColumns S (2*k+1)
  let W := nextColumns Z (2*k+1)
  change carry S (2*k+1)=0 at hs0
  change carry Z (2*k+1)=0 at hz0
  change carry S k=1 at hSL
  change carry Z k=0 at hZL
  change W k≤9 at hSmall
  have hMirror : 2*k-1-m=k := by omega
  have hqk : q k=6 := by
    have h := hq.2.2.2.1 m (by omega)
    rw [hMirror,hqm] at h
    exact h.symm
  have hQLk : carry q k=0 := by
    rw [hkm]
    change (q m+carry q m)/10=0
    rw [hqm,hQLm]
  have hInside : k<2*k := by omega
  have hSk : S k=12 := by
    change nextColumns q (2*k) k=12
    rw [even_center_overflow q k hg]
    simp [extended,hInside,output,hqk,hQLk]
  have hZk := odd_center_no_overflow S k hs0
  change Z k=2*((S k+carry S k)%10) at hZk
  rw [hSk,hSL] at hZk
  change Z k=6 at hZk
  have hWk := odd_center_no_overflow Z k hz0
  change W k=2*((Z k+carry Z k)%10) at hWk
  rw [hZk,hZL] at hWk
  change W k=12 at hWk
  omega

private theorem odd_five_boundary_impossible
    (e u : Nat → Nat) (E L m k : Nat)
    (he : Admissible E e)
    (hQAdm : Admissible L (nextColumns (nextColumns (nextColumns u L) L) L))
    (hkm : k=m+1) (hE : E=2*k) (hL : L=2*k+1)
    (heg : carry e E=1)
    (heu : ∀ n, n<L → nextColumns e E n=u n)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (heAt : e m=u m+5) (heLow : carry e k=1)
    (hQLm : carry (nextColumns (nextColumns (nextColumns u L) L) L) m=0)
    (hOut : FiveFourOutputProfile u L m)
    (hFour : FourTailPoint (nextColumns (nextColumns (nextColumns u L) L) L) L m) :
    False := by
  subst E
  subst L
  let T := nextColumns u (2*k+1)
  let R := nextColumns T (2*k+1)
  let Q := nextColumns R (2*k+1)
  let S := nextColumns Q (2*k+1)
  change Admissible (2*k+1) Q at hQAdm
  change carry T (2*k+1)=0 at hT0
  change carry R (2*k+1)=0 at hR0
  change carry Q (2*k+1)=1 at hQg
  change carry Q m=0 at hQLm
  change FourTailPoint Q (2*k+1) m at hFour
  obtain ⟨hRows,hUValues,huK,hTK,hRK,_hEtaBound,_hThetaBound,_hPhiBound⟩ := hOut
  change carry u (m+1)=0 at huK
  change carry T (m+1)=1 at hTK
  change carry R (m+1)=0 at hRK
  rw [←hkm] at huK hTK hRK
  have hInsideE : k<2*k := by omega
  have hMirrorE : 2*k-1-m=k := by omega
  have heK : e k=u m+5 := by
    have h := he.2.2.2.1 m (by omega)
    rw [hMirrorE,heAt] at h
    exact h.symm
  have huGrow := even_center_overflow e k heg
  rw [heu k (by omega)] at huGrow
  have heExt : extended e (2*k) k=(u m+6)%10 := by
    simp [extended,hInsideE,output,heK,heLow,Nat.add_assoc]
  rw [heExt] at huGrow
  have huKValues : u k=2 ∨ u k=4 := by
    rcases hUValues with h5 | h6
    · left
      simpa only [h5] using huGrow
    · right
      simpa only [h6] using huGrow
  have hTCenter := odd_center_no_overflow u k hU0
  change T k=2*((u k+carry u k)%10) at hTCenter
  rw [huK] at hTCenter
  have hTKValues : T k=4 ∨ T k=8 := by
    rcases huKValues with h2 | h4
    · left
      simpa only [h2] using hTCenter
    · right
      simpa only [h4] using hTCenter
  have hIndex : (2*k+1)-(m+1)=k+1 := by omega
  have hEta : carry u ((2*k+1)-(m+1))=0 := by
    rw [hIndex]
    change (u k+carry u k)/10=0
    rw [huK]
    rcases huKValues with h2 | h4
    · rw [h2]
    · rw [h4]
  have hTheta : carry T ((2*k+1)-(m+1))=0 := by
    rw [hIndex]
    change (T k+carry T k)/10=0
    rw [hTK]
    rcases hTKValues with h4 | h8
    · rw [h4]
    · rw [h8]
  have hRow : u m=5 ∧ Q m=5 := by
    rcases hRows with h | h | h | h | h | h | h
    all_goals rcases h with ⟨huAt,hTAt,hRAt,hQAt,hEtaAt,hThetaAt,hPhiAt⟩
    all_goals change carry T ((2*k+1)-(m+1)) = _ at hThetaAt
    · exact ⟨huAt,hQAt⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  have huKTwo : u k=2 := by simpa only [hRow.1] using huGrow
  have hTKFour : T k=4 := by simpa only [huKTwo] using hTCenter
  have hRCenter := odd_center_no_overflow T k hT0
  change R k=2*((T k+carry T k)%10) at hRCenter
  rw [hTKFour,hTK] at hRCenter
  change R k=10 at hRCenter
  have hQCenter := odd_center_no_overflow R k hR0
  change Q k=2*((R k+carry R k)%10) at hQCenter
  rw [hRCenter,hRK] at hQCenter
  change Q k=0 at hQCenter
  have hQLk : carry Q k=0 := by
    rw [hkm]
    change (Q m+carry Q m)/10=0
    rw [hRow.2,hQLm]
  have hQLNext : carry Q (k+1)=0 := by
    change (Q k+carry Q k)/10=0
    rw [hQCenter,hQLk]
  have hMirrorQ : (2*k+1)-1-m=k+1 := by omega
  have hQHigh : Q (k+1)=5 := by
    have h := hQAdm.2.2.2.1 m (by omega)
    rw [hMirrorQ,hRow.2] at h
    exact h.symm
  have hHighInside : k+1<2*k+1 := by omega
  have hSCenter := odd_center_overflow Q k hQg
  change S k=(Q k+carry Q k)%10+extended Q (2*k+1) (k+1) at hSCenter
  have hSk : S k=5 := by
    simpa [hQCenter,hQLk,hQLNext,hQHigh,extended,hHighInside,output] using hSCenter
  have wQ : nextWidth Q (2*k+1)=(2*k+1)+1 := by simp [nextWidth,hQg]
  have hSAdm : Admissible ((2*k+1)+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next Q (2*k+1) hQAdm
  have hMirrorS : ((2*k+1)+1)-1-k=k+1 := by omega
  have hSHigh : S (k+1)=5 := by
    have h := hSAdm.2.2.2.1 k (by omega)
    rw [hMirrorS,hSk] at h
    exact h.symm
  obtain ⟨_hCover,_hSValues,hSLow,hFive,_hSix,_hSeven,_hNine⟩ := hFour
  change carry S (m+1)=1 at hSLow
  rw [←hkm] at hSLow
  have hFiveInfo := hFive (Or.inl hRow.2)
  obtain ⟨_hSM,hSBack,_hZM,_hWM,_hZNext⟩ := hFiveInfo
  change carry S (((2*k+1)+1)-(m+1))=1 at hSBack
  have hBackIndex : ((2*k+1)+1)-(m+1)=k+2 := by omega
  rw [hBackIndex] at hSBack
  have hSNext : carry S (k+1)=0 := by
    change (S k+carry S k)/10=0
    rw [hSk,hSLow]
  have hSNextNext : carry S (k+2)=0 := by
    change (S (k+1)+carry S (k+1))/10=0
    rw [hSHigh,hSNext]
  omega

private theorem five_four_next_center_gap
    (a e u : Nat → Nat) (A E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ n, n<L → nextColumns e E n=u n)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ n, n<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) n≤9)
    (hBefore : i+1<A/2)
    (hProfile : FiveFollowingProfile a e u A E L i)
    (hNext : FiveFourNextProfile a e u A E L i) :
    ((i+1)+1)+1<A/2 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  let j := (i+1)+1
  let m := j+1
  let k := m+1
  have hmj : m=j+1 := rfl
  have hkm : k=m+1 := rfl
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change (∀ n, n<L+1 → nextColumns Z (L+1) n≤9) at hSmall
  change m<A/2
  obtain ⟨_haJ,heJ,_huJ,haJL,haJB,_haJN,_heJN,_heJB,hPorts,_hPoint,_hCover,_hUN,_hTN,_hRN,_hPhysical⟩ := hProfile
  change e j=4 at heJ
  change carry a j=0 at haJL
  change carry a (A-j)=1 at haJB
  change OrdinaryNinePorts Q L j at hPorts
  obtain ⟨hmA,hmL,hQjFour,_huLow,_huBack,_hTLow,_hTBack,_hRLow,_hRBack,hFour,hOut,heAt,_heLow,_heBack,heNext,_haLow,_haAt,_haNext,_haBound⟩ := hNext
  change m<A at hmA
  change m<L at hmL
  change Q j=4 at hQjFour
  change FourTailPoint Q L m at hFour
  change FiveFourOutputProfile u L m at hOut
  change e m=u m+5 at heAt
  change carry e k=1 at heNext
  have hQLj : carry Q j=1 := hPorts.2.1
  have hQLm : carry Q m=0 := by
    change (Q j+carry Q j)/10=0
    rw [hQjFour,hQLj]
  have hjLe : j≤A/2 := by dsimp [j]; omega
  have hjLt : j<A/2 := by
    apply Classical.byContradiction
    intro hn
    have hjEq : j=A/2 := by omega
    have hParity : A=2*j ∨ A=2*j+1 := by omega
    rcases hParity with hEven | hOdd
    · have hIndex : A-j=j := by omega
      rw [hIndex] at haJB
      omega
    · have hIndex : E-1-j=m := by omega
      have h := he.2.2.2.1 j (by omega)
      rw [hIndex,heJ] at h
      omega
  have hmLe : m≤A/2 := by omega
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  apply Classical.byContradiction
  intro hn
  have hmEq : m=A/2 := by omega
  have hParity : A=2*m ∨ A=2*m+1 := by omega
  rcases hParity with hEven | hOdd
  · have hLWidth : L=2*k := by omega
    have hEWidth : E=2*m+1 := by omega
    have hCenter : m=E-1-m := by omega
    have heEven := he.2.2.2.2 m (by omega) hCenter
    have hUValues : u m=5 ∨ u m=6 := hOut.2.1
    have huFive : u m=5 := by omega
    obtain ⟨hRows,_hValues,huNext,hTNext,hRNext,_hEtaBound,_hThetaBound,_hPhiBound⟩ := hOut
    change carry u (m+1)=0 at huNext
    change carry T (m+1)=1 at hTNext
    change carry R (m+1)=0 at hRNext
    have hIndex : L-(m+1)=m+1 := by omega
    have hEta : carry u (L-(m+1))=0 := by simpa only [hIndex] using huNext
    have hTheta : carry T (L-(m+1))=1 := by simpa only [hIndex] using hTNext
    have hPhi : carry R (L-(m+1))=0 := by simpa only [hIndex] using hRNext
    have hQm : Q m=6 := by
      rcases hRows with h | h | h | h | h | h | h
      all_goals rcases h with ⟨huAt,hTAt,hRAt,hQAt,hEtaAt,hThetaAt,hPhiAt⟩
      all_goals change Q m = _ at hQAt
      all_goals change carry T (L-(m+1)) = _ at hThetaAt
      all_goals change carry R (L-(m+1)) = _ at hPhiAt
      all_goals omega
    have hSL : carry S k=1 := by simpa only [k] using hFour.2.2.1
    have hSix := hFour.2.2.2.2.1 (Or.inl hQm)
    have hZL : carry Z k=0 := by simpa only [k] using hSix.2.2.2
    exact even_six_boundary_impossible Q L m k hQAdm hkm hLWidth
      hQg hS0 hZ0 hQm hQLm hSL hZL (hSmall k (by omega))
  · have hEWidth : E=2*k := by omega
    have hLWidth : L=2*k+1 := by omega
    exact odd_five_boundary_impossible e u E L m k he hQAdm hkm hEWidth hLWidth
      heg heu hU0 hT0 hR0 hQg heAt heNext hQLm hOut hFour


theorem same_rows_five_following_strict_next_center_gap
    (a e u : Nat → Nat) (A E L i : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9)
    (hBefore : i+1<A/2)
    (hProfile : FiveFollowingProfile a e u A E L i) :
    ((FiveFollowingProfile a e u A E L i ∧
    (nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9 →
      FiveNineReturnProfile a e u A E L i)) ∧
    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i))) ∧
    ((i+1)+1)+1<A/2 := by
  have hParent := same_rows_five_following_four_or_nine a e u A E L i
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile
  refine ⟨hParent,?_⟩
  rcases hParent.2.1 with hFour | hNine
  · exact five_four_next_center_gap a e u A E L i he hu hAE hEL heg heu
      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile (hParent.2.2 hFour)
  · exact (hParent.1.2 hNine).1

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap.same_rows_five_following_strict_next_center_gap


end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap
