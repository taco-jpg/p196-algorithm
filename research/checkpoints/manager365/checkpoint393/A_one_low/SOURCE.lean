import P196.Direct196Overflow.AZeroTwelveHighTransfer

/-!
The actual OneLowTail/H7 successor reaches the existing SixExit with H10.
The existing SixExit exclusion has B1/2 premises and is not applied here.
-/
namespace Direct196Overflow.AZeroOneLowTransfer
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
set_option autoImplicit false
set_option Elab.async false

private theorem next_fields (s u : State) (a : Nat)
    (ht : Transition s a u) :
    u.overflow = s.overflow ∧ u.low = (a+s.low)/10 := by
  exact ⟨by simpa only [nextState] using congrArg State.overflow ht.2.2.2.2,
    by simpa only [nextState] using congrArg State.low ht.2.2.2.2⟩

private theorem growing_delay (s u : State) (a : Nat)
    (ht : Transition s a u) (hg : s.overflow = 1) :
    u.delay.toNat = (a+u.high)%10 := by
  have hd := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hd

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

private theorem balance_output_lower (h h' : State) (a B y : Nat)
    (balance : Balance h B) (emission : emit h a h'.high=y) :
    B≤y+1 := by
  obtain ⟨ho,hl,hh,equation⟩ := balance
  have output : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  omega

private theorem minimum_output_fields (h h' : State) (a B : Nat)
    (ht : Transition h a h') (balance : Balance h B)
    (emission : emit h a h'.high+1=B) :
    a=9 ∧ h.low=1 ∧ h.high=0 ∧ Ports h' 1 1 0 ∧ h'.delay.toNat=9 := by
  obtain ⟨ho,hl,hh,equation⟩ := balance
  have cap := ht.1
  have bit := ht.2.2.1
  have quotient := ht.2.2.2.1
  have output : (a+h.low)%10+h.delay.toNat+1=B := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  have values : a=9 ∧ h.low=1 ∧ h.high=0 ∧ h'.high=0 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨values.1,values.2.1,values.2.2.1,⟨?_,?_,?_⟩,?_⟩
  all_goals omega

theorem one_low_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : OneLowTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=2 ∧ b=5 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧
      Ports g' 0 0 0 ∧ f'.overflow=1 ∧ f'.low=0 ∧ f'.high≤1 ∧
      f'.delay.toNat=5+f'.high ∧ Ports e' 0 0 1) ∨
    (a=6 ∧ b=14 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ SixExit g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  have ga := gt.1
  have gb := gt.2.2.1
  have fa := ft.1
  have fb := ft.2.2.1
  have ea := et.1
  have eb := et.2.2.1
  have gq := gt.2.2.2.1
  have fq := ft.2.2.2.1
  have eq := et.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : (a+1)%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl] using gm
  have fe : b%10+f.high=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have arms :
      (a=2 ∧ b=5 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ g'.high=0 ∧ e'.high=1) ∨
      (a=6 ∧ b=14 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ g'.high=1 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases arms with two | six
  · left
    refine ⟨two.1,two.2.1,two.2.2.1,two.2.2.2.1,two.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    refine ⟨six.1,six.2.1,six.2.2.1,six.2.2.2.1,six.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

def OneLowSixExitAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  OneLowTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
  Balance (actualState (N-1) h i) 7 ∧ 2*i<N ∧
  g i=6 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧ (actualState N f i).high=1 ∧
  h i=9 ∧ (actualState (N-1) h i).low=1 ∧
  (actualState (N-1) h i).high=0 ∧
  Ports (actualState (N-1) h (i+1)) 1 1 0 ∧
  (actualState (N-1) h (i+1)).delay.toNat=9 ∧
  Balance (actualState (N-1) h (i+1)) 10 ∧
  SixExit (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  2*(i+1)<N-1 ∧ FourCenters N h g f e

theorem actual_one_low_six_exit
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (tail : OneLowTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 7) :
    OneLowSixExitAt N i h g f e d := by
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd tail.1.2.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := one_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  have lower := balance_output_lower _ _ (h i) 7 (g i) balance hm
  have six : g i=6 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧
      (actualState N f i).high=1 ∧
      SixExit (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases arms with two | six
    · omega
    · exact six
  obtain ⟨g6,f14,e5,d11,fh1,next⟩ := six
  obtain ⟨h9,hLo,hHi,nextPorts,nextDelay⟩ := minimum_output_fields
    _ _ (h i) 7 ht balance (by rw [hm,g6])
  have hRoom : 2*i<N-1 := by
    by_cases hRoom : 2*i<N-1
    · exact hRoom
    · have meeting : (actualState (N-1) h i).low=
          (actualState (N-1) h i).high := by
        change carry h i=carry h ((N-1)-i)
        congr 1
        omega
      omega
  have nextRoom := AZeroNineRoom.actual_nine_advances_room
    h (N-1) i rows.hAd hRoom hLo hHi h9
  have nextLo := nextPorts.2.1
  have nextHi := nextPorts.2.2
  have nextBalance : Balance (actualState (N-1) h (i+1)) 10 := by
    refine ⟨nextPorts.1,?_,?_,?_⟩
    all_goals omega
  exact ⟨tail,balance,room,g6,f14,e5,d11,fh1,h9,hLo,hHi,
    nextPorts,nextDelay,nextBalance,next,nextRoom,actual_four_centers N h g f e d rows⟩


def TwelveUpperTail (g f e : State) : Prop :=
  Ports g 0 1 1 ∧ f.overflow=1 ∧ f.low=0 ∧ f.high≤1 ∧
    f.delay.toNat=5+f.high ∧ Ports e 0 1 0

def SeventeenLowTail (g f e : State) : Prop :=
  Ports g 0 1 0 ∧ f.overflow=1 ∧ f.low=1 ∧ f.high≤1 ∧
    f.delay.toNat=4+f.high ∧ Ports e 0 1 0

def SixTenStepAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixExit (actualState N g j) (actualState N f j) (actualState (N+1) e j) ∧
  Ports (actualState (N-1) h j) 1 1 0 ∧
  (actualState (N-1) h j).delay.toNat=9 ∧
  Balance (actualState (N-1) h j) 10 ∧ 2*j<N-1 ∧ FourCenters N h g f e ∧
  ((g j=12 ∧ f j=5 ∧ e j=10 ∧ d j=0 ∧ h j=2 ∧
     (actualState N f j).high=0 ∧
     TwelveUpperTail (actualState N g (j+1)) (actualState N f (j+1))
       (actualState (N+1) e (j+1)) ∧
     Balance (actualState (N-1) h (j+1)) 2 ∧ 2*(j+1)≤N) ∨
   (g j=17 ∧ f j=14 ∧ e j=10 ∧ d j=0 ∧ h j=7 ∧
     (actualState N f j).high=1 ∧
     SeventeenLowTail (actualState N g (j+1)) (actualState N f (j+1))
       (actualState (N+1) e (j+1)) ∧
     Balance (actualState (N-1) h (j+1)) 7 ∧ 2*(j+1)<N))

theorem actual_six_ten_step
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*j<N-1)
    (tail : SixExit (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (hPorts : Ports (actualState (N-1) h j) 1 1 0)
    (hDelay : (actualState (N-1) h j).delay.toNat=9) :
    SixTenStepAt N j h g f e d := by
  have domain : j<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N j h g f e d rows domain
  have arms := six_exit_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary j (by omega))
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  obtain ⟨ho,hl,hh⟩ := hPorts
  have hb10 : Balance (actualState (N-1) h j) 10 :=
    ⟨ho,by omega,by omega,by omega⟩
  obtain ⟨ng,nl⟩ := next_fields _ _ (g j) gt
  obtain ⟨nf,fl'⟩ := next_fields _ _ (f j) ft
  obtain ⟨ne,el'⟩ := next_fields _ _ (e j) et
  have fd' := growing_delay _ _ (f j) ft fo
  have fb := ft.2.2.1
  have eb := et.2.2.1
  have fq := ft.2.2.2.1
  have output : (e j)%10+(e j+(actualState (N+1) e (j+1)).high)%10=d j := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have hq := ht.2.2.2.1
  rw [hh] at hq
  have hbit := ht.2.2.1
  have hout : (h j+1)%10+9=g j := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false,hl,hDelay] using hm
  have hcap := ht.1
  have nextWeak : 2*(j+1)≤N := by omega
  refine ⟨⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩,
    ⟨ho,hl,hh⟩,hDelay,hb10,room,actual_four_centers N h g f e d rows,?_⟩
  rcases arms with twelve | seventeen
  · obtain ⟨g12,f5,e10,d0,gHi⟩ := twelve
    have values : h j=2 ∧ (actualState N f j).high=0 ∧
        (actualState (N+1) e (j+1)).high=0 := by omega
    have next : TwelveUpperTail (actualState N g (j+1))
        (actualState N f (j+1)) (actualState (N+1) e (j+1)) := by
      refine ⟨⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
      all_goals omega
    have hb := balance_step _ _ (h j) 10 12 ht hb10
      (hm.trans g12) (by decide) (by decide)
    exact Or.inl ⟨g12,f5,e10,d0,values.1,values.2.1,next,by simpa using hb,nextWeak⟩
  · obtain ⟨g17,f14,e10,d0,gHi⟩ := seventeen
    have values : h j=7 ∧ (actualState N f j).high=1 ∧
        (actualState (N+1) e (j+1)).high=0 := by omega
    have next : SeventeenLowTail (actualState N g (j+1))
        (actualState N f (j+1)) (actualState (N+1) e (j+1)) := by
      refine ⟨⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
      all_goals omega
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
    have hb := balance_step _ _ (h j) 10 17 ht hb10
      (hm.trans g17) (by decide) (by decide)
    exact Or.inr ⟨g17,f14,e10,d0,values.1,values.2.1,next,by simpa using hb,strict⟩

theorem twelve_upper_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : TwelveUpperTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    a=9 ∧ b=0 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ HighZeroTail g' f' e' := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  have ga := gt.1
  have gb := gt.2.2.1
  have fa := ft.1
  have fb := ft.2.2.1
  have ea := et.1
  have eb := et.2.2.1
  have gq := gt.2.2.2.1
  have fq := ft.2.2.2.1
  have eq := et.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : (a+1)%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl] using gm
  have fe : b%10+(5+f.high)=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : (c+1)%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el] using em
  have values : a=9 ∧ b=0 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧
      g'.high=1 ∧ e'.high=0 := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have fd' := growing_delay f f' b ft fo
  refine ⟨values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2.1,
    ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
  all_goals omega

theorem seventeen_low_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : SeventeenLowTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=4 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ BridgeZero g' f' e') ∨
    (a=9 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ LowNine g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := tail
  have ga := gt.1
  have gb := gt.2.2.1
  have fa := ft.1
  have fb := ft.2.2.1
  have ea := et.1
  have eb := et.2.2.1
  have gq := gt.2.2.2.1
  have fq := ft.2.2.2.1
  have eq := et.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : (a+1)%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl] using gm
  have fe : (b+1)%10+(4+f.high)=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd] using fm
  have ee : (c+1)%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el] using em
  have arms :
      (a=4 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧
        g'.high=0 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=9 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧
        g'.high=0 ∧ f'.high=1 ∧ e'.high=0) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have fd' := growing_delay f f' b ft fo
  rcases arms with four | nine
  · left
    refine ⟨four.1,four.2.1,four.2.2.1,four.2.2.2.1,four.2.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    refine ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,nine.2.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

def TwelveUpperReturnAt (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveUpperTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
  Balance (actualState (N-1) h k) 2 ∧ 2*k<N ∧
  g k=9 ∧ f k=0 ∧ e k=5 ∧ d k=11 ∧ (actualState N f k).high=0 ∧
  HighZeroTail (actualState N g (k+1)) (actualState N f (k+1))
    (actualState (N+1) e (k+1)) ∧
  Balance (actualState (N-1) h (k+1)) 7 ∧ 2*(k+1)≤N ∧ FourCenters N h g f e

theorem actual_twelve_upper_return
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*k≤N)
    (tail : TwelveUpperTail (actualState N g k) (actualState N f k)
      (actualState (N+1) e k))
    (balance : Balance (actualState (N-1) h k) 2) :
    TwelveUpperReturnAt N k h g f e d := by
  have positive := nongrowing_low_one_index N k g rows.gAd rows.gEnd tail.1.2.1
  have domain : k<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows domain
  obtain ⟨g9,f0,e5,d11,fh0,next⟩ := twelve_upper_step
    _ _ _ _ _ _ _ _ _ _ tail gt ft et gm fm em (rows.binary k (by omega))
  have strict : 2*k<N := by
    by_cases strict : 2*k<N
    · exact strict
    · have width : N=2*k := by omega
      have parity := rows.eAd.2.2.2.2 k (by omega) (by omega)
      omega
  have nextRoom : 2*(k+1)≤N := by
    by_cases nextRoom : 2*(k+1)≤N
    · exact nextRoom
    · have width : N=2*k+1 := by omega
      have parity := rows.gAd.2.2.2.2 k (by omega) (by omega)
      omega
  have hb := balance_step _ _ (h k) 2 9 ht balance
    (hm.trans g9) (by decide) (by decide)
  exact ⟨tail,balance,strict,g9,f0,e5,d11,fh0,next,by simpa using hb,
    nextRoom,actual_four_centers N h g f e d rows⟩

def SeventeenLowReturnAt (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  SeventeenLowTail (actualState N g k) (actualState N f k)
    (actualState (N+1) e k) ∧
  Balance (actualState (N-1) h k) 7 ∧ 2*k<N ∧
  g k=9 ∧ f k=9 ∧ e k=5 ∧ d k=11 ∧ (actualState N f k).high=1 ∧
  LowNine (actualState N g (k+1)) (actualState N f (k+1))
    (actualState (N+1) e (k+1)) ∧
  Balance (actualState (N-1) h (k+1)) 2 ∧ 2*(k+1)<N ∧ FourCenters N h g f e

theorem actual_seventeen_low_return
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*k<N)
    (tail : SeventeenLowTail (actualState N g k) (actualState N f k)
      (actualState (N+1) e k))
    (balance : Balance (actualState (N-1) h k) 7) :
    SeventeenLowReturnAt N k h g f e d := by
  have domain : k<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows domain
  have arms := seventeen_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary k (by omega))
  have lower := balance_output_lower _ _ (h k) 7 (g k) balance hm
  have nine : g k=9 ∧ f k=9 ∧ e k=5 ∧ d k=11 ∧
      (actualState N f k).high=1 ∧
      LowNine (actualState N g (k+1)) (actualState N f (k+1))
        (actualState (N+1) e (k+1)) := by
    rcases arms with four | nine
    · omega
    · exact nine
  obtain ⟨g9,f9,e5,d11,fh1,next⟩ := nine
  have nextWeak : 2*(k+1)≤N := by
    by_cases nextWeak : 2*(k+1)≤N
    · exact nextWeak
    · have width : N=2*k+1 := by omega
      have parity := rows.gAd.2.2.2.2 k (by omega) (by omega)
      omega
  have nextRoom : 2*(k+1)<N := by
    by_cases nextRoom : 2*(k+1)<N
    · exact nextRoom
    · have meeting : (actualState N g (k+1)).low=
          (actualState N g (k+1)).high := by
        change carry g (k+1)=carry g (N-(k+1))
        congr 1
        omega
      have lo := next.1.2.1
      have hi := next.1.2.2
      omega
  have hb := balance_step _ _ (h k) 7 9 ht balance
    (hm.trans g9) (by decide) (by decide)
  exact ⟨tail,balance,room,g9,f9,e5,d11,fh1,next,by simpa using hb,
    nextRoom,actual_four_centers N h g f e d rows⟩

def SixTenReturnedAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixTenStepAt N j h g f e d ∧
  ((g j=12 ∧ TwelveUpperReturnAt N (j+1) h g f e d) ∨
   (g j=17 ∧ SeventeenLowReturnAt N (j+1) h g f e d))

theorem actual_supplied_six_ten_returns
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : SixTenStepAt N j h g f e d) :
    SixTenReturnedAt N j h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨tail,hPorts,hDelay,balance,room,centers,arms⟩ := given
  rcases arms with twelve | seventeen
  · obtain ⟨g12,f5,e10,d0,h2,fh0,next,hb2,nextRoom⟩ := twelve
    exact Or.inl ⟨g12,actual_twelve_upper_return N (j+1) h g f e d
      rows nextRoom next hb2⟩
  · obtain ⟨g17,f14,e10,d0,h7,fh1,next,hb7,nextRoom⟩ := seventeen
    exact Or.inr ⟨g17,actual_seventeen_low_return N (j+1) h g f e d
      rows nextRoom next hb7⟩

def OneLowCompleteAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  OneLowSixExitAt N i h g f e d ∧ SixTenReturnedAt N (i+1) h g f e d

theorem actual_supplied_one_low_complete
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : OneLowSixExitAt N i h g f e d) :
    OneLowCompleteAt N i h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨tail,balance,room,g6,f14,e5,d11,fh1,h9,hLo,hHi,
    nextPorts,nextDelay,nextBalance,next,nextRoom,centers⟩ := given
  have step := actual_six_ten_step N (i+1) h g f e d rows
    nextRoom next nextPorts nextDelay
  exact actual_supplied_six_ten_returns N (i+1) h g f e d rows step


def OneRefinedSixLowAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixLowNextAt N j h g f e d ∧
  (g j=10 → OneLowCompleteAt N (j+1) h g f e d)

theorem actual_supplied_one_refined_six
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : SixLowNextAt N j h g f e d) :
    OneRefinedSixLowAt N j h g f e d := by
  refine ⟨given,?_⟩
  intro value
  obtain ⟨tail,balance,room,centers,arms⟩ := given
  rcases arms with nine | ten
  · have other := nine.1
    omega
  · obtain ⟨g10,f0,e5,d11,fh0,next,hb7,nextRoom⟩ := ten
    have step := actual_one_low_six_exit N (j+1) h g f e d rows nextRoom next hb7
    exact actual_supplied_one_low_complete N (j+1) h g f e d rows step

def OneRefinedTwelveAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveHighCompleteAt N i h g f e d ∧ OneRefinedSixLowAt N (i+1) h g f e d

theorem actual_supplied_one_refined_twelve
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveHighCompleteAt N i h g f e d) :
    OneRefinedTwelveAt N i h g f e d := by
  exact ⟨given,actual_supplied_one_refined_six N (i+1) h g f e d rows given.2⟩

def OneRefinedControlAt (N i B : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveRefinedControlAt N i B h g f e d ∧
  (g i=12 → OneRefinedTwelveAt N (i+1) h g f e d)

theorem actual_supplied_one_refined_control
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveRefinedControlAt N i B h g f e d) :
    OneRefinedControlAt N i B h g f e d := by
  refine ⟨given,?_⟩
  intro value
  exact actual_supplied_one_refined_twelve N (i+1) h g f e d rows (given.2 value)

def OneZeroAdvanceAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroAdvanceAt N i h g f e d ∧
  (HighZeroCenterAt N i 0 h g f e d ∨
   (N/2-(i+1)<N/2-i ∧ g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
     (actualState N f i).high=0 ∧ OneRefinedControlAt N (i+1) 9 h g f e d))

theorem actual_supplied_one_zero_advance
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ZeroAdvanceAt N i h g f e d) :
    OneZeroAdvanceAt N i h g f e d := by
  refine ⟨given,?_⟩
  rcases given.2 with center | interior
  · exact Or.inl center
  · obtain ⟨rank,g9,f0,e0,d0,fh0,next⟩ := interior
    exact Or.inr ⟨rank,g9,f0,e0,d0,fh0,
      actual_supplied_one_refined_control N (i+1) 9 h g f e d rows next⟩

def OneControlledSixteenAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveControlledSixteenAt N j h g f e d ∧
  (g j=9 → OneZeroAdvanceAt N (j+1) h g f e d)

theorem actual_supplied_one_controlled_sixteen
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveControlledSixteenAt N j h g f e d) :
    OneControlledSixteenAt N j h g f e d := by
  refine ⟨given,?_⟩
  intro value
  exact actual_supplied_one_zero_advance N (j+1) h g f e d rows (given.2 value)

def OneControlledHighSevenAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveControlledHighSevenAt N i h g f e d ∧
  (HighSevenEvenCenter N i h g f e d ∨
    (2*(i+1)≤N ∧ OneControlledSixteenAt N (i+1) h g f e d))

theorem actual_supplied_one_controlled_high_seven
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveControlledHighSevenAt N i h g f e d) :
    OneControlledHighSevenAt N i h g f e d := by
  refine ⟨given,?_⟩
  rcases given.2 with center | interior
  · exact Or.inl center
  · exact Or.inr ⟨interior.1,
      actual_supplied_one_controlled_sixteen N (i+1) h g f e d rows interior.2⟩

def OneControlledSuccessor (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveControlledSuccessor N i h g f e d ∧
  (g i=16 → OneControlledHighSevenAt N (i+1) h g f e d)

theorem actual_supplied_one_controlled_successor
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveControlledSuccessor N i h g f e d) :
    OneControlledSuccessor N i h g f e d := by
  refine ⟨given,?_⟩
  intro value
  exact actual_supplied_one_controlled_high_seven N (i+1) h g f e d rows (given.2 value)

def OneControlledBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveControlledBlock N start h g f e d ∧
  (∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧ OneControlledSuccessor N (k+1) h g f e d)

theorem actual_supplied_one_controlled_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : TwelveControlledBlock N start h g f e d) :
    OneControlledBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨zeroBlock,highSevenBlock,controlled,k,sk,kr,odd,prefix,
    g14,f9,e0,d0,high,balance,successor⟩ := given
  exact ⟨k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,
    actual_supplied_one_controlled_successor N (k+1) h g f e d rows successor⟩

def OneResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  TwelveResetData t L m d e f ∧
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    ((carry (columnSum f (L-1)) ((L-1)-(m+5))=0 ∧
      columnSum g (L-1) (m+5)=0 ∧ columnSum f (L-1) (m+5)=0 ∧
      CenteredZeroBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)) ∨
     (carry (columnSum f (L-1)) ((L-1)-(m+5))=1 ∧
      columnSum g (L-1) (m+5)=4 ∧ columnSum f (L-1) (m+5)=9 ∧
      OneControlledBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)))

theorem actual_supplied_one_data
    (t L m : Nat) (d e f : Nat → Nat)
    (given : TwelveResetData t L m d e f) :
    OneResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨highZero,highSeven,lowData,highCenter,retained,g,h,history,outcome,arms⟩ := given
  refine ⟨g,h,history,outcome,?_⟩
  have rows := outcome.1
  rcases arms with zero | nine
  · exact Or.inl zero
  · exact Or.inr ⟨nine.1,nine.2.1,nine.2.2.1,
      actual_supplied_one_controlled_block (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)
        rows nine.2.2.2⟩

theorem actual_first_hit_one_low
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
      (∀ (m : Nat) (e f : Nat → Nat), L = 2*m+13 →
        Canonical (orbit 196 (t-1)) e L →
        Canonical (orbit 196 (t-2)) f (L-1) →
        carry (columnSum e L) L = 0 →
        carry (columnSum f (L-1)) (L-1) = 1 →
        wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 10 →
        wordPrefix (columnSum f (L-1)) (m+5) =
          ZeroGapASecond.join [14,14,0] m 0 [14,14] →
        AZeroThirteenSameHistory.ThirteenBoundaryData t m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat), 2*m+13≤L →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L=0 →
      carry (columnSum f (L-1)) (L-1)=1 →
      wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5)=
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      ActualResetSuffixData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ActualResetSuffixData t L m d e f → ResolvedResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ResolvedResetData t L m d e f → HighCenterResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighCenterResetData t L m d e f → CompletedLowNineData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      CompletedLowNineData t L m d e f → HighSevenResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighSevenResetData t L m d e f → HighZeroResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighZeroResetData t L m d e f → TwelveResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      TwelveResetData t L m d e f → OneResetData t L m d e f) := by
  have old := actual_first_hit_twelve_high t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_one_data t L m d e f given

end Direct196Overflow.AZeroOneLowTransfer
