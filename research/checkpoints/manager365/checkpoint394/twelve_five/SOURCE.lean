import P196.Direct196Overflow.AZeroTwoSevenCorridor

/-!
The missing same-row TwelveHigh/H5 transfer. The original public scalar
classifiers are reused without changing their carry orientation.
The actual next H balance is one. Its SixLow branch retains both original
alternatives before the genuine following OneLow/H9 contradiction removes
the G10 alternative. NineTail/H8 remains an open actual endpoint.
-/
namespace Direct196Overflow.AZeroTwelveFiveTransfer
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
open Direct196Overflow.AZeroTwoSevenCorridor
set_option autoImplicit false
set_option Elab.async false

/- Six literal private physical helpers are credited in the construction
record. The public twelve_high_step, six_low_step and one_low_step bodies
are not copied. -/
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

private theorem actual_nine_alias_impossible
    (N i lo : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (nine : f i=9)
    (alias : NineAliasTail lo (actualState N g (i+1))
      (actualState N f (i+1)) (actualState (N+1) e (i+1))) : False := by
  have nextRoom : 2*(i+1)≤N := by
    by_cases nextRoom : 2*(i+1)≤N
    · exact nextRoom
    · have width : N=2*i+1 := by omega
      have parity := rows.fAd.2.2.2.2 i (by omega) (by omega)
      omega
  obtain ⟨gPorts,fPorts,delay,ePorts⟩ := alias
  have trap : AZeroAbsorbingHigh.HighTrapped
      (actualState N f (i+1)) (actualState (N+1) e (i+1)) :=
    ⟨fPorts.1,fPorts.2.1,fPorts.2.2,delay,ePorts.2.2⟩
  exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
    f e N (N+1) (i+1) rows.fAd rows.eAd (by omega) nextRoom
    (fun j hj => rows.fMap j (by omega))) trap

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

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
  omega

private theorem balance_output_lower (h h' : State) (a B y : Nat)
    (balance : Balance h B) (emission : emit h a h'.high=y) :
    B≤y+1 := by
  obtain ⟨ho,hl,hh,equation⟩ := balance
  have output : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  omega

def TwelveFiveStepAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveHighTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
  Balance (actualState (N-1) h i) 5 ∧ 2*i<N ∧
  g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧ (actualState N f i).high=1 ∧
  SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 1 ∧ 2*(i+1)<N ∧ FourCenters N h g f e

theorem actual_twelve_five_forces_six
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (tail : TwelveHighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 5) :
    TwelveFiveStepAt N i h g f e d := by
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd tail.1.2.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := twelve_high_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  have lower := balance_output_lower _ _ (h i) 5 (g i) balance hm
  have six : g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧
      (actualState N f i).high=1 ∧
      SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases arms with two | six | four | nine
    · omega
    · exact six
    · exact False.elim (actual_nine_alias_impossible N i 0 h g f e d rows room
        four.2.1 four.2.2.2.2.2)
    · exact False.elim (actual_nine_alias_impossible N i 1 h g f e d rows room
        nine.2.1 nine.2.2.2.2.2)
  obtain ⟨g6,f14,e10,d0,fh1,next⟩ := six
  have hb := balance_step _ _ (h i) 5 6 ht balance
    (hm.trans g6) (by decide) (by decide)
  have weak : 2*(i+1)≤N := by
    by_cases weak : 2*(i+1)≤N
    · exact weak
    · have width : N=2*i+1 := by omega
      have meeting : (actualState (N+1) e (i+1)).low=
          (actualState (N+1) e (i+1)).high := by
        change carry e (i+1)=carry e ((N+1)-(i+1))
        congr 1
        omega
      have lo := next.2.2.2.2.2.2.1
      have hi := next.2.2.2.2.2.2.2
      omega
  have strict : 2*(i+1)<N := by
    by_cases strict : 2*(i+1)<N
    · exact strict
    · have meeting : (actualState N g (i+1)).low=
          (actualState N g (i+1)).high := by
        change carry g (i+1)=carry g (N-(i+1))
        congr 1
        omega
      have lo := next.1.2.1
      have hi := next.1.2.2
      omega
  exact ⟨tail,balance,room,g6,f14,e10,d0,fh1,next,by simpa using hb,
    strict,actual_four_centers N h g f e d rows⟩

def SixLowOneNextAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixLowTail (actualState N g j) (actualState N f j) (actualState (N+1) e j) ∧
  Balance (actualState (N-1) h j) 1 ∧ 2*j<N ∧ FourCenters N h g f e ∧
  ((g j=9 ∧ f j=9 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=1 ∧
    NineTail (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 8 ∧ 2*(j+1)<N) ∨
   (g j=10 ∧ f j=0 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=0 ∧
    OneLowTail (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 9 ∧ 2*(j+1)<N))

theorem actual_six_low_one_next
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*j<N)
    (tail : SixLowTail (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (balance : Balance (actualState (N-1) h j) 1) :
    SixLowOneNextAt N j h g f e d := by
  have domain : j<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N j h g f e d rows domain
  have arms := six_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary j (by omega))
  have upper := balance_output_upper _ _ (h j) 1 (g j) ht balance hm
  have live :
      (g j=9 ∧ f j=9 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=1 ∧
        NineTail (actualState N g (j+1)) (actualState N f (j+1))
          (actualState (N+1) e (j+1))) ∨
      (g j=10 ∧ f j=0 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=0 ∧
        OneLowTail (actualState N g (j+1)) (actualState N f (j+1))
          (actualState (N+1) e (j+1))) := by
    rcases arms with nine | ten | fourteen
    · exact Or.inl nine
    · exact Or.inr ten
    · omega
  have valueCases : g j=9 ∨ g j=10 := by
    rcases live with nine | ten
    · exact Or.inl nine.1
    · exact Or.inr ten.1
  have nextWeak : 2*(j+1)≤N := by
    by_cases nextWeak : 2*(j+1)≤N
    · exact nextWeak
    · have width : N=2*j+1 := by omega
      have centerValue := actual_H_even_center_balance N j 1 h g f e d rows
        (by omega) balance
      omega
  refine ⟨tail,balance,room,actual_four_centers N h g f e d rows,?_⟩
  rcases live with nine | ten
  · obtain ⟨g9,f9,e5,d11,fh1,next⟩ := nine
    have hb := balance_step _ _ (h j) 1 9 ht balance
      (hm.trans g9) (by decide) (by decide)
    have strict : 2*(j+1)<N := by
      by_cases strict : 2*(j+1)<N
      · exact strict
      · have meeting : (actualState N g (j+1)).low=
            (actualState N g (j+1)).high := by
          change carry g (j+1)=carry g (N-(j+1))
          congr 1
          omega
        have lo := next.1.2.1
        have hi := next.1.2.2
        omega
    exact Or.inl ⟨g9,f9,e5,d11,fh1,next,by simpa using hb,strict⟩
  · obtain ⟨g10,f0,e5,d11,fh0,next⟩ := ten
    have hb := balance_step _ _ (h j) 1 10 ht balance
      (hm.trans g10) (by decide) (by decide)
    have strict : 2*(j+1)<N := by
      by_cases strict : 2*(j+1)<N
      · exact strict
      · have meeting : (actualState N g (j+1)).low=
            (actualState N g (j+1)).high := by
          change carry g (j+1)=carry g (N-(j+1))
          congr 1
          omega
        have lo := next.1.2.1
        have hi := next.1.2.2
        omega
    exact Or.inr ⟨g10,f0,e5,d11,fh0,next,by simpa using hb,strict⟩

theorem actual_one_low_nine_impossible
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*k<N)
    (tail : OneLowTail (actualState N g k) (actualState N f k)
      (actualState (N+1) e k))
    (balance : Balance (actualState (N-1) h k) 9) : False := by
  have positive := nongrowing_low_one_index N k g rows.gAd rows.gEnd tail.1.2.1
  have domain : k<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows domain
  have arms := one_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary k (by omega))
  have lower := balance_output_lower _ _ (h k) 9 (g k) balance hm
  rcases arms with two | six <;> omega

def SixLowOneReturnedAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixLowOneNextAt N j h g f e d ∧
  g j=9 ∧ f j=9 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=1 ∧
  NineTail (actualState N g (j+1)) (actualState N f (j+1))
    (actualState (N+1) e (j+1)) ∧
  Balance (actualState (N-1) h (j+1)) 8 ∧ 2*(j+1)<N ∧ FourCenters N h g f e

theorem actual_six_low_one_returns
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*j<N)
    (tail : SixLowTail (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (balance : Balance (actualState (N-1) h j) 1) :
    SixLowOneReturnedAt N j h g f e d := by
  have step := actual_six_low_one_next N j h g f e d rows room tail balance
  refine ⟨step,?_⟩
  rcases step.2.2.2.2 with nine | ten
  · obtain ⟨g9,f9,e5,d11,fh1,next,hb,nextRoom⟩ := nine
    exact ⟨g9,f9,e5,d11,fh1,next,hb,nextRoom,actual_four_centers N h g f e d rows⟩
  · obtain ⟨g10,f0,e5,d11,fh0,next,hb,nextRoom⟩ := ten
    exact False.elim (actual_one_low_nine_impossible N (j+1) h g f e d rows
      nextRoom next hb)

def TwelveFiveReturnedAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveFiveAt N i h g f e d ∧
  TwelveFiveStepAt N (i+1) h g f e d ∧
  SixLowOneReturnedAt N (i+2) h g f e d

theorem actual_supplied_twelve_five_return
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (known : TwelveFiveAt N i h g f e d) :
    TwelveFiveReturnedAt N i h g f e d := by
  obtain ⟨_incoming,_high,g12,f5,e5,d11,fh0,next,hb,nextRoom,centers⟩ := known
  have step := actual_twelve_five_forces_six N (i+1) h g f e d rows
    nextRoom next hb
  refine ⟨known,step,?_⟩
  obtain ⟨_tail,_balance,_room,g6,f14,e10,d0,fh1,nextSix,hb1,sixRoom,_centers⟩ := step
  have returned := actual_six_low_one_returns N ((i+1)+1) h g f e d rows
    sixRoom nextSix hb1
  simpa [Nat.add_assoc] using returned

end Direct196Overflow.AZeroTwelveFiveTransfer
