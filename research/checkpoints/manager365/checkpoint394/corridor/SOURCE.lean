import P196.Direct196Overflow.AZeroOneLowTransfer

/-!
The actual HighZero/LowNine corridor with H balances two and seven.
The G/F odd-center boundary is impossible; the even-center boundary retains
four correlated H profiles and all four original Terminal contracts.
Nine steps exchange the two balances within the same physical row.
The conditional HighZero/H7 twelve edge reaches TwelveHigh/H5; the existing
TwelveHigh/H3 consumer does not apply. No global exclusion is asserted.
-/
namespace Direct196Overflow.AZeroTwoSevenCorridor
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
set_option autoImplicit false
set_option Elab.async false

/- The three private physical helpers are literal donor declarations:
AZeroOneLowTransfer (first two), AZeroLowNineTransfer (third). -/
private theorem physical_steps (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hi : i<N-1) :
    Transition (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)) ∧
    Transition (actualState N g i) (g i) (actualState N g (i+1)) ∧
    Transition (actualState N f i) (f i) (actualState N f (i+1)) ∧
    Transition (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)) ∧
    emit (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)).high=g i ∧
    emit (actualState N g i) (g i) (actualState N g (i+1)).high=f i ∧
    emit (actualState N f i) (f i) (actualState N f (i+1)).high=e i ∧
    emit (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)).high=d i := by
  exact ⟨actual_transition_full _ _ rows.hAd i hi,
    actual_transition_full _ _ rows.gAd i (by omega),
    actual_transition_full _ _ rows.fAd i (by omega),
    actual_transition_full _ _ rows.eAd i (by omega),
    (actual_emit_full _ _ rows.hAd i hi).trans (rows.hMap i (by omega)),
    (actual_emit_full _ _ rows.gAd i (by omega)).trans (rows.gMap i (by omega)),
    (actual_emit_full _ _ rows.fAd i (by omega)).trans (rows.fMap i (by omega)),
    (actual_emit_full _ _ rows.eAd i (by omega)).trans (rows.eMap i (by omega))⟩

private theorem nongrowing_low_one_index
    (N i : Nat) (q : Nat → Nat) (ad : Admissible N q)
    (ending : carry q N=0) (low : carry q i=1) : 2≤i := by
  have positive := ad.1
  have last : N-1+1=N := by omega
  have recurrence : carry q ((N-1)+1)=(q (N-1)+carry q (N-1))/10 := rfl
  rw [last,ending] at recurrence
  have mirror : q 0=q (N-1) := by
    simpa only [Nat.sub_zero] using ad.2.2.2.1 0 ad.1
  have first : carry q 1=0 := by
    simp only [carry,Nat.add_zero]
    omega
  have nonzero : i≠0 := by
    intro zero
    have impossible : (0 : Nat)=1 := by simpa only [zero,carry] using low
    omega
  have notOne : i≠1 := by
    intro one
    rw [one,first] at low
    omega
  omega

private theorem actual_H_even_center_balance
    (N k B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : N-1=2*k) (balance : Balance (actualState (N-1) h k) B) :
    g k=2*B := by
  have domain : k<N := by have := rows.hAd.1; omega
  have index : (N-1)-k=k := by omega
  have meeting : (actualState (N-1) h k).low=
      (actualState (N-1) h k).high := by
    change carry h k=carry h ((N-1)-k)
    rw [index]
  have delay : (actualState (N-1) h k).delay.toNat=extended h (N-1) k := by
    simp [actualState,rows.hEnd,index]
  have equation := balance.2.2.2
  have value : extended h (N-1) k=B := by omega
  have overflow : carry h (2*k)=1 := by simpa only [center] using rows.hEnd
  have centerMap := even_center_overflow h k overflow
  have image := rows.hMap k domain
  rw [center] at image value
  omega

def TwoSevenAt (N i B : Nat) (h g f e : Nat → Nat) : Prop :=
  (B=2 ∨ B=7) ∧ Balance (actualState (N-1) h i) B ∧ 2*i≤N ∧
  (HighZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∨
   LowNine (actualState N g i) (actualState N f i) (actualState (N+1) e i))

def TwoSevenEvenCenterAt (N i B : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwoSevenAt N i B h g f e ∧ N=2*i ∧ 2≤i ∧
  HighZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
  g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧ (actualState N f i).high=0 ∧
  ((B=2 ∧ h (i-1)=2 ∧ h (i-2)=7 ∧ carry h (i-1)=0 ∧ carry h i=0) ∨
   (B=2 ∧ h (i-1)=2 ∧ h (i-2)=16 ∧ carry h (i-1)=1 ∧ carry h i=0) ∨
   (B=7 ∧ h (i-1)=16 ∧ h (i-2)=2 ∧ carry h (i-1)=0 ∧ carry h i=1) ∨
   (B=7 ∧ h (i-1)=16 ∧ h (i-2)=11 ∧ carry h (i-1)=1 ∧ carry h i=1)) ∧
  inputCenter (N-1) h=some (h (i-1)) ∧
  inputCenter N g=none ∧ inputCenter N f=none ∧
  inputCenter (N+1) e=some 0 ∧ FourCenters N h g f e

theorem actual_two_seven_odd_center_impossible
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwoSevenAt N i B h g f e) (center : N=2*i+1) : False := by
  obtain ⟨modes,balance,room,tail⟩ := known
  have low : carry g i=1 := by
    rcases tail with high | low
    · exact high.1.2.1
    · exact low.1.2.1
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd low
  have domain : i<N-1 := by omega
  have centerValue := actual_H_even_center_balance N i B h g f e d rows
    (by omega) balance
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  rcases tail with high | low
  · have arms := high_zero_step _ _ _ _ _ _ _ _ _ _ high
      gt ft et gm fm em (rows.binary i (by omega))
    rcases modes with two | seven <;>
      rcases arms with nine | twelve | sixteen <;> omega
  · have arms := low_nine_step _ _ _ _ _ _ _ _ _ _ low
      gt ft et gm fm em (rows.binary i (by omega))
    have parity := rows.fAd.2.2.2.2 i (by omega) (by omega)
    rcases modes with two | seven <;>
      rcases arms with nine | four | six <;> omega

theorem actual_two_seven_even_center
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwoSevenAt N i B h g f e) (center : N=2*i) :
    TwoSevenEvenCenterAt N i B h g f e d := by
  obtain ⟨modes,balance,room,tail⟩ := known
  have high : HighZeroTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) := by
    rcases tail with high | low
    · exact high
    · have meeting : (actualState N g i).low=(actualState N g i).high := by
        change carry g i=carry g (N-i)
        congr 1
        omega
      have lo := low.1.2.1
      have hi := low.1.2.2
      omega
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd high.1.2.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := high_zero_step _ _ _ _ _ _ _ _ _ _ high
    gt ft et gm fm em (rows.binary i (by omega))
  have eParity := rows.eAd.2.2.2.2 i (by omega) (by omega)
  have values : g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      (actualState N f i).high=0 := by
    rcases arms with nine | twelve | sixteen
    · exact ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,nine.2.2.2.2.1⟩
    · omega
    · omega
  have previousDomain : i-1<N-1 := by omega
  have previous : (N-1)-i=i-1 := by omega
  have previousNext : (i-1)+1=i := by omega
  have delay : (actualState (N-1) h i).delay.toNat=
      (h (i-1)+carry h (i-1))%10 := by
    simp [actualState,rows.hEnd,previous,extended,output,previousDomain]
  have recurrence : carry h i=(h (i-1)+carry h (i-1))/10 := by
    simpa only [previousNext] using
      (show carry h ((i-1)+1)=(h (i-1)+carry h (i-1))/10 from rfl)
  have hLow : (actualState (N-1) h i).low=carry h i := rfl
  have hHigh : (actualState (N-1) h i).high=carry h (i-1) := by
    simp only [actualState,previous]
  have lowBound := balance.2.1
  have highBound := balance.2.2.1
  have equation := balance.2.2.2
  have parity := rows.hAd.2.2.2.2 (i-1) previousDomain (by omega)
  have centerRelation : h (i-1)=B+9*carry h i := by omega
  have emission : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=9 := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false] using hm.trans values.1
  have cap := ht.1
  have bit := ht.2.2.1
  have quotient := ht.2.2.2.1
  have reflected := rows.hAd.2.2.2.1 i domain
  have reflectedIndex : (N-1)-1-i=i-2 := by omega
  rw [reflectedIndex] at reflected
  have profiles :
      (B=2 ∧ h (i-1)=2 ∧ h (i-2)=7 ∧ carry h (i-1)=0 ∧ carry h i=0) ∨
      (B=2 ∧ h (i-1)=2 ∧ h (i-2)=16 ∧ carry h (i-1)=1 ∧ carry h i=0) ∨
      (B=7 ∧ h (i-1)=16 ∧ h (i-2)=2 ∧ carry h (i-1)=0 ∧ carry h i=1) ∨
      (B=7 ∧ h (i-1)=16 ∧ h (i-2)=11 ∧ carry h (i-1)=1 ∧ carry h i=1) := by
    rcases modes with two | seven <;> omega
  have hMod : (N-1)%2=1 := by omega
  have gMod : N%2=0 := by omega
  have eMod : (N+1)%2=1 := by omega
  have hHalf : (N-1)/2=i-1 := by omega
  have eHalf : (N+1)/2=i := by omega
  refine ⟨known,center,positive,high,values.1,values.2.1,values.2.2.1,
    values.2.2.2.1,values.2.2.2.2,profiles,?_,?_,?_,?_,
    actual_four_centers N h g f e d rows⟩
  · simp only [inputCenter,hMod,Nat.one_ne_zero,if_false,hHalf]
  · simp only [inputCenter,gMod,if_pos rfl]
  · simp only [inputCenter,gMod,if_pos rfl]
  · simp only [inputCenter,eMod,Nat.one_ne_zero,if_false,eHalf,values.2.2.1]

def TwoSevenNineAt (N i B : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwoSevenAt N i B h g f e ∧ g i=9 ∧ 2*i<N ∧ B+(9-B)=9 ∧
  ((HighZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
    f i=0 ∧ (actualState N f i).high=0 ∧
    HighZeroTail (actualState N g (i+1)) (actualState N f (i+1))
      (actualState (N+1) e (i+1))) ∨
   (LowNine (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
    f i=9 ∧ LowNine (actualState N g (i+1)) (actualState N f (i+1))
      (actualState (N+1) e (i+1)) ∧ 2*(i+1)<N)) ∧
  e i=0 ∧ d i=0 ∧ TwoSevenAt N (i+1) (9-B) h g f e ∧ FourCenters N h g f e

theorem actual_two_seven_nine_step
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwoSevenAt N i B h g f e)
    (inside : 2*i<N) (nine : g i=9) :
    TwoSevenNineAt N i B h g f e d := by
  obtain ⟨modes,balance,room,tail⟩ := known
  have low : carry g i=1 := by
    rcases tail with high | low
    · exact high.1.2.1
    · exact low.1.2.1
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd low
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have nextRoom : 2*(i+1)≤N := by
    by_cases nextRoom : 2*(i+1)≤N
    · exact nextRoom
    · have parity := rows.gAd.2.2.2.2 i (by omega) (by omega)
      omega
  have hb := balance_step _ _ (h i) B 9 ht balance (hm.trans nine)
    (by rcases modes with two | seven <;> omega)
    (by rcases modes with two | seven <;> omega)
  have flip : 9-B=2 ∨ 9-B=7 := by rcases modes with two | seven <;> omega
  have total : B+(9-B)=9 := by rcases modes with two | seven <;> omega
  rcases tail with high | low
  · have arms := high_zero_step _ _ _ _ _ _ _ _ _ _ high
      gt ft et gm fm em (rows.binary i (by omega))
    have step : g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
        (actualState N f i).high=0 ∧
        HighZeroTail (actualState N g (i+1)) (actualState N f (i+1))
          (actualState (N+1) e (i+1)) := by
      rcases arms with good | twelve | sixteen
      · exact good
      · omega
      · omega
    obtain ⟨g9,f0,e0,d0,fh0,next⟩ := step
    exact ⟨known,nine,inside,total,Or.inl ⟨high,f0,fh0,next⟩,e0,d0,
      ⟨flip,hb,nextRoom,Or.inl next⟩,actual_four_centers N h g f e d rows⟩
  · have arms := low_nine_step _ _ _ _ _ _ _ _ _ _ low
      gt ft et gm fm em (rows.binary i (by omega))
    have step : g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
        LowNine (actualState N g (i+1)) (actualState N f (i+1))
          (actualState (N+1) e (i+1)) := by
      rcases arms with good | four | six
      · exact good
      · omega
      · omega
    obtain ⟨g9,f9,e0,d0,next⟩ := step
    have nextStrict : 2*(i+1)<N := by
      by_cases nextStrict : 2*(i+1)<N
      · exact nextStrict
      · have meeting : (actualState N g (i+1)).low=
            (actualState N g (i+1)).high := by
          change carry g (i+1)=carry g (N-(i+1))
          congr 1
          omega
        have lo := next.1.2.1
        have hi := next.1.2.2
        omega
    exact ⟨known,nine,inside,total,Or.inr ⟨low,f9,next,nextStrict⟩,e0,d0,
      ⟨flip,hb,nextRoom,Or.inr next⟩,actual_four_centers N h g f e d rows⟩

def TwoSevenCorridorAt (N i B : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwoSevenAt N i B h g f e ∧ FourCenters N h g f e ∧ N≠2*i+1 ∧
  (N=2*i → TwoSevenEvenCenterAt N i B h g f e d) ∧
  (g i=9 → TwoSevenEvenCenterAt N i B h g f e d ∨
    TwoSevenNineAt N i B h g f e d)

theorem actual_two_seven_corridor
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwoSevenAt N i B h g f e) :
    TwoSevenCorridorAt N i B h g f e d := by
  refine ⟨known,actual_four_centers N h g f e d rows,?_,?_,?_⟩
  · exact actual_two_seven_odd_center_impossible N i B h g f e d rows known
  · exact actual_two_seven_even_center N i B h g f e d rows known
  · intro nine
    by_cases center : N=2*i
    · exact Or.inl (actual_two_seven_even_center N i B h g f e d rows known center)
    · exact Or.inr (actual_two_seven_nine_step N i B h g f e d rows known
        (by have := known.2.2.1; omega) nine)

def TwelveFiveAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwoSevenAt N i 7 h g f e ∧
  HighZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
  g i=12 ∧ f i=5 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=0 ∧
  TwelveHighTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 5 ∧ 2*(i+1)<N ∧ FourCenters N h g f e

theorem actual_two_seven_twelve_edge
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwoSevenAt N i 7 h g f e)
    (high : HighZeroTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i)) (twelve : g i=12) :
    TwelveFiveAt N i h g f e d := by
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd high.1.2.1
  have room := known.2.2.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := high_zero_step _ _ _ _ _ _ _ _ _ _ high
    gt ft et gm fm em (rows.binary i (by omega))
  have step : g i=12 ∧ f i=5 ∧ e i=5 ∧ d i=11 ∧
      (actualState N f i).high=0 ∧
      TwelveHighTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases arms with nine | good | sixteen
    · omega
    · exact good
    · omega
  obtain ⟨g12,f5,e5,d11,fh0,next⟩ := step
  have strict : 2*i<N := by
    by_cases strict : 2*i<N
    · exact strict
    · have parity := rows.eAd.2.2.2.2 i (by omega) (by omega)
      omega
  have nextWeak : 2*(i+1)≤N := by
    by_cases nextWeak : 2*(i+1)≤N
    · exact nextWeak
    · have parity := rows.fAd.2.2.2.2 i (by omega) (by omega)
      omega
  have nextRoom : 2*(i+1)<N := by
    by_cases nextRoom : 2*(i+1)<N
    · exact nextRoom
    · have meeting : (actualState N g (i+1)).low=
          (actualState N g (i+1)).high := by
        change carry g (i+1)=carry g (N-(i+1))
        congr 1
        omega
      have lo := next.1.2.1
      have hi := next.1.2.2
      omega
  have hb := balance_step _ _ (h i) 7 12 ht known.2.1
    (hm.trans g12) (by decide) (by decide)
  exact ⟨known,high,g12,f5,e5,d11,fh0,next,by simpa using hb,nextRoom,
    actual_four_centers N h g f e d rows⟩

def OneLowCorridorAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  OneLowCompleteAt N i h g f e d ∧
  ((g (i+1)=12 ∧ TwoSevenCorridorAt N (i+3) 7 h g f e d) ∨
   (g (i+1)=17 ∧ TwoSevenCorridorAt N (i+3) 2 h g f e d))

theorem actual_one_low_corridor
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : OneLowCompleteAt N i h g f e d) :
    OneLowCorridorAt N i h g f e d := by
  refine ⟨known,?_⟩
  rcases known.2.2 with upper | lower
  · obtain ⟨g12,tail,balance,room,g9,f0,e5,d11,fh0,next,hb,nextRoom,centers⟩ := upper
    have supplied : TwoSevenAt N (i+3) 7 h g f e := by
      refine ⟨Or.inr rfl,?_,?_,Or.inl ?_⟩
      · simpa [Nat.add_assoc] using hb
      · simpa [Nat.add_assoc] using nextRoom
      · simpa [Nat.add_assoc] using next
    exact Or.inl ⟨g12,actual_two_seven_corridor N (i+3) 7 h g f e d rows supplied⟩
  · obtain ⟨g17,tail,balance,room,g9,f9,e5,d11,fh1,next,hb,nextRoom,centers⟩ := lower
    have supplied : TwoSevenAt N (i+3) 2 h g f e := by
      refine ⟨Or.inl rfl,?_,?_,Or.inr ?_⟩
      · simpa [Nat.add_assoc] using hb
      · have strict : 2*(i+3)<N := by simpa [Nat.add_assoc] using nextRoom
        omega
      · simpa [Nat.add_assoc] using next
    exact Or.inr ⟨g17,actual_two_seven_corridor N (i+3) 2 h g f e d rows supplied⟩

end Direct196Overflow.AZeroTwoSevenCorridor
