import P196.Direct196Overflow.AZeroHighZeroControl

/-!
Consume the actual TwelveHighTail/H3 state. E0/1 is retained throughout.
Both F9 aliases remain in the scalar theorem and are removed only by the
same actual F-to-E trap with room derived before its application.
-/
namespace Direct196Overflow.AZeroTwelveHighTransfer
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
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

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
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

def TwoTail (g f e : State) : Prop :=
  Ports g 0 0 0 ∧ f.overflow=1 ∧ f.low=0 ∧ f.high≤1 ∧
    f.delay.toNat=5+f.high ∧ Ports e 0 1 0

def SixLowTail (g f e : State) : Prop :=
  Ports g 0 0 1 ∧ f.overflow=1 ∧ f.low=1 ∧ f.high≤1 ∧
    f.delay.toNat=4+f.high ∧ Ports e 0 1 0

def NineAliasTail (lo : Nat) (g f e : State) : Prop :=
  Ports g 0 lo 0 ∧ Ports f 1 0 1 ∧ f.delay.toNat=0 ∧ Ports e 0 1 1

def OneLowTail (g f e : State) : Prop :=
  Ports g 0 1 0 ∧ f.overflow=1 ∧ f.low=0 ∧ f.high≤1 ∧
    f.delay.toNat=f.high ∧ Ports e 0 0 0

theorem twelve_high_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : TwelveHighTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=2 ∧ b=5 ∧ c=10 ∧ d=0 ∧ f.high=0 ∧ TwoTail g' f' e') ∨
    (a=6 ∧ b=14 ∧ c=10 ∧ d=0 ∧ f.high=1 ∧ SixLowTail g' f' e') ∨
    (a=4 ∧ b=9 ∧ c=15 ∧ d=11 ∧ f.high=1 ∧ NineAliasTail 0 g' f' e') ∨
    (a=9 ∧ b=9 ∧ c=15 ∧ d=11 ∧ f.high=1 ∧ NineAliasTail 1 g' f' e') := by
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
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have arms :
      (a=2 ∧ b=5 ∧ c=10 ∧ d=0 ∧ f.high=0 ∧ g'.high=0 ∧ e'.high=0) ∨
      (a=6 ∧ b=14 ∧ c=10 ∧ d=0 ∧ f.high=1 ∧ g'.high=1 ∧ e'.high=0) ∨
      (a=4 ∧ b=9 ∧ c=15 ∧ d=11 ∧ f.high=1 ∧ g'.high=0 ∧
        f'.high=1 ∧ e'.high=1) ∨
      (a=9 ∧ b=9 ∧ c=15 ∧ d=11 ∧ f.high=1 ∧ g'.high=0 ∧
        f'.high=1 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases arms with two | six | four | nine
  · left
    refine ⟨two.1,two.2.1,two.2.2.1,two.2.2.2.1,two.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    left
    refine ⟨six.1,six.2.1,six.2.2.1,six.2.2.2.1,six.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    right
    left
    refine ⟨four.1,four.2.1,four.2.2.1,four.2.2.2.1,four.2.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    right
    right
    refine ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,nine.2.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

private theorem minimum_output_low_trap
    (h h' g' : State) (a B : Nat)
    (ht : Transition h a h') (balance : Balance h B)
    (emission : emit h a h'.high+1=B) (gHigh : g'.high=0) :
    a=9 ∧ h.low=1 ∧ h.high=0 ∧ AZeroAbsorbingLow.LowTrapped h' g' := by
  obtain ⟨ho,hl,hh,hb⟩ := balance
  have cap := ht.1
  have bit := ht.2.2.1
  have quotient := ht.2.2.2.1
  have equation : (a+h.low)%10+h.delay.toNat+1=B := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using emission
  have values : a=9 ∧ h.low=1 ∧ h.high=0 ∧ h'.high=0 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨values.1,values.2.1,values.2.2.1,?_,?_,?_,?_,gHigh⟩
  all_goals omega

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

def TwelveHighAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveHighTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
  Balance (actualState (N-1) h i) 3 ∧ 2*i<N ∧
  g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧ (actualState N f i).high=1 ∧
  SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
    (actualState (N+1) e (i+1)) ∧
  Balance (actualState (N-1) h (i+1)) 3 ∧ 2*(i+1)<N ∧
  FourCenters N h g f e

theorem actual_twelve_high_forces_six
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (tail : TwelveHighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 3) :
    TwelveHighAt N i h g f e d := by
  have positive := nongrowing_low_one_index N i g rows.gAd rows.gEnd tail.1.2.1
  have domain : i<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := twelve_high_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary i (by omega))
  have six : g i=6 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧
      (actualState N f i).high=1 ∧
      SixLowTail (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) := by
    rcases arms with two | six | four | nine
    · obtain ⟨g2,f5,e10,d0,fh0,next⟩ := two
      obtain ⟨h9,hLo,hHi,trap⟩ := minimum_output_low_trap
        _ _ _ (h i) 3 ht balance (by rw [hm,g2])
        next.1.2.2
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
      exact False.elim ((AZeroActualDualTrap.physical_successor_avoids_low_trap
        h g (N-1) N (i+1) rows.hAd rows.gAd (by omega) (by omega)
        (fun j hj => rows.hMap j (by omega))) trap)
    · exact six
    · exact False.elim (actual_nine_alias_impossible N i 0 h g f e d rows room
        four.2.1 four.2.2.2.2.2)
    · exact False.elim (actual_nine_alias_impossible N i 1 h g f e d rows room
        nine.2.1 nine.2.2.2.2.2)
  obtain ⟨g6,f14,e10,d0,fh1,next⟩ := six
  have hb := balance_step _ _ (h i) 3 6 ht balance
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

theorem six_low_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (tail : SixLowTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=9 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ NineTail g' f' e') ∨
    (a=10 ∧ b=0 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ OneLowTail g' f' e') ∨
    (a=14 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ HighTail g' f' e') := by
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
  have ge : a%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl,Nat.add_zero] using gm
  have fe : (b+1)%10+(4+f.high)=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd] using fm
  have ee : (c+1)%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el] using em
  have arms :
      (a=9 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ g'.high=1 ∧
        f'.high=1 ∧ e'.high=0) ∨
      (a=10 ∧ b=0 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ g'.high=0 ∧ e'.high=0) ∨
      (a=14 ∧ b=9 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ g'.high=1 ∧
        f'.high=1 ∧ e'.high=0) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases arms with nine | ten | fourteen
  · left
    refine ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,nine.2.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    left
    refine ⟨ten.1,ten.2.1,ten.2.2.1,ten.2.2.2.1,ten.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    right
    refine ⟨fourteen.1,fourteen.2.1,fourteen.2.2.1,fourteen.2.2.2.1,
      fourteen.2.2.2.2.1,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

def SixLowNextAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  SixLowTail (actualState N g j) (actualState N f j) (actualState (N+1) e j) ∧
  Balance (actualState (N-1) h j) 3 ∧ 2*j<N ∧
  FourCenters N h g f e ∧
  ((g j=9 ∧ f j=9 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=1 ∧
     NineTail (actualState N g (j+1)) (actualState N f (j+1))
       (actualState (N+1) e (j+1)) ∧
     Balance (actualState (N-1) h (j+1)) 6 ∧ 2*(j+1)<N) ∨
   (g j=10 ∧ f j=0 ∧ e j=5 ∧ d j=11 ∧ (actualState N f j).high=0 ∧
     OneLowTail (actualState N g (j+1)) (actualState N f (j+1))
       (actualState (N+1) e (j+1)) ∧
     Balance (actualState (N-1) h (j+1)) 7 ∧ 2*(j+1)<N))

theorem actual_six_low_next
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*j<N)
    (tail : SixLowTail (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (balance : Balance (actualState (N-1) h j) 3) :
    SixLowNextAt N j h g f e d := by
  have domain : j<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N j h g f e d rows domain
  have arms := six_low_step _ _ _ _ _ _ _ _ _ _ tail
    gt ft et gm fm em (rows.binary j (by omega))
  have upper := balance_output_upper _ _ (h j) 3 (g j) ht balance hm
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
      have hCenter : N-1=2*j := by omega
      have centerValue := actual_H_even_center_balance N j 3 h g f e d rows
        hCenter balance
      omega
  refine ⟨tail,balance,room,actual_four_centers N h g f e d rows,?_⟩
  rcases live with nine | ten
  · obtain ⟨g9,f9,e5,d11,fh1,next⟩ := nine
    have hb := balance_step _ _ (h j) 3 9 ht balance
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
    have hb := balance_step _ _ (h j) 3 10 ht balance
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

def TwelveHighCompleteAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  TwelveHighAt N i h g f e d ∧ SixLowNextAt N (i+1) h g f e d

theorem actual_complete_twelve_high
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*i<N)
    (tail : TwelveHighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 3) :
    TwelveHighCompleteAt N i h g f e d := by
  have step := actual_twelve_high_forces_six N i h g f e d rows room tail balance
  refine ⟨step,?_⟩
  obtain ⟨_tail,_balance,_room,g6,f14,e10,d0,fh1,next,hb3,nextRoom,centers⟩ := step
  exact actual_six_low_next N (i+1) h g f e d rows nextRoom next hb3

def TwelveRefinedControlAt (N i B : Nat) (h g f e d : Nat → Nat) : Prop :=
  HighZeroControlAt N i B h g f e d ∧
  (g i=12 → TwelveHighCompleteAt N (i+1) h g f e d)

theorem actual_refined_high_zero
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : HighZeroControlAt N i B h g f e d) :
    TwelveRefinedControlAt N i B h g f e d := by
  refine ⟨given,?_⟩
  intro value
  obtain ⟨tail,modes,balance,room,centers,arms⟩ := given
  rcases arms with center | interior
  · have other := center.2.2.1
    omega
  · obtain ⟨rank,branches⟩ := interior
    rcases branches with nine | twelve | sixteen
    · have other := nine.1
      omega
    · obtain ⟨b9,g12,f5,e5,d11,fh0,next,hb3,nextRoom⟩ := twelve
      exact actual_complete_twelve_high N (i+1) h g f e d rows nextRoom next hb3
    · have other := sixteen.2.1
      omega

def ZeroAdvanceAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  HighZeroControlAt N i 0 h g f e d ∧
  (HighZeroCenterAt N i 0 h g f e d ∨
   (N/2-(i+1)<N/2-i ∧ g i=9 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
     (actualState N f i).high=0 ∧ TwelveRefinedControlAt N (i+1) 9 h g f e d))

theorem actual_zero_advance
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : HighZeroControlAt N i 0 h g f e d) :
    ZeroAdvanceAt N i h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨tail,modes,balance,room,centers,arms⟩ := given
  rcases arms with center | interior
  · exact Or.inl center
  · obtain ⟨rank,branches⟩ := interior
    rcases branches with nine | twelve | sixteen
    · obtain ⟨g9,f0,e0,d0,fh0,next,hb9,nextRoom⟩ := nine
      have balance9 : Balance (actualState (N-1) h (i+1)) 9 := by
        simpa only [Nat.sub_zero] using hb9
      have nextControl := actual_high_zero_control N (i+1) 9 h g f e d
        rows nextRoom next (Or.inr rfl) balance9
      exact Or.inr ⟨rank,g9,f0,e0,d0,fh0,
        actual_refined_high_zero N (i+1) 9 h g f e d rows nextControl⟩
    · have impossible := twelve.1
      omega
    · have impossible := sixteen.1
      omega

def TwelveControlledSixteenAt (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroControlledSixteenAt N j h g f e d ∧
  (g j=9 → ZeroAdvanceAt N (j+1) h g f e d)

theorem actual_supplied_twelve_controlled_sixteen
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ZeroControlledSixteenAt N j h g f e d) :
    TwelveControlledSixteenAt N j h g f e d := by
  refine ⟨given,?_⟩
  intro value
  exact actual_zero_advance N (j+1) h g f e d rows (given.2 value)

def TwelveControlledHighSevenAt (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroControlledHighSevenAt N i h g f e d ∧
  (HighSevenEvenCenter N i h g f e d ∨
    (2*(i+1)≤N ∧ TwelveControlledSixteenAt N (i+1) h g f e d))

theorem actual_supplied_twelve_controlled_high_seven
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ZeroControlledHighSevenAt N i h g f e d) :
    TwelveControlledHighSevenAt N i h g f e d := by
  refine ⟨given,?_⟩
  rcases given.2 with center | interior
  · exact Or.inl center
  · exact Or.inr ⟨interior.1,
      actual_supplied_twelve_controlled_sixteen N (i+1) h g f e d rows interior.2⟩

def TwelveControlledSuccessor (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroControlledSuccessor N i h g f e d ∧
  (g i=16 → TwelveControlledHighSevenAt N (i+1) h g f e d)

theorem actual_supplied_twelve_controlled_successor
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ZeroControlledSuccessor N i h g f e d) :
    TwelveControlledSuccessor N i h g f e d := by
  refine ⟨given,?_⟩
  intro value
  exact actual_supplied_twelve_controlled_high_seven N (i+1) h g f e d rows (given.2 value)

def TwelveControlledBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ZeroControlledBlock N start h g f e d ∧
  (HighSevenControlledBlock N start h g f e d ∧
  (CompletedControlledNineBlock N start h g f e d ∧
  (∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧ TwelveControlledSuccessor N (k+1) h g f e d)))

theorem actual_supplied_twelve_controlled_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ZeroControlledBlock N start h g f e d) :
    TwelveControlledBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨highSevenBlock,controlled,k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,successor⟩ :=
    given
  exact ⟨highSevenBlock,controlled,k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,
    actual_supplied_twelve_controlled_successor N (k+1) h g f e d rows successor⟩

def TwelveResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  HighZeroResetData t L m d e f ∧
  (HighSevenResetData t L m d e f ∧
  (CompletedLowNineData t L m d e f ∧
  (HighCenterResetData t L m d e f ∧
  (ResolvedResetData t L m d e f ∧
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
      TwelveControlledBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)))))))

theorem actual_supplied_twelve_data
    (t L m : Nat) (d e f : Nat → Nat)
    (given : HighZeroResetData t L m d e f) :
    TwelveResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨highSeven,lowData,highCenter,retained,g,h,history,outcome,arms⟩ := given
  refine ⟨highSeven,lowData,highCenter,retained,g,h,history,outcome,?_⟩
  have rows := outcome.1
  rcases arms with zero | nine
  · exact Or.inl zero
  · exact Or.inr ⟨nine.1,nine.2.1,nine.2.2.1,
      actual_supplied_twelve_controlled_block (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)
        rows nine.2.2.2⟩

theorem actual_first_hit_twelve_high
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      HighZeroResetData t L m d e f → TwelveResetData t L m d e f) := by
  have old := actual_first_hit_high_zero_control t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_twelve_data t L m d e f given

end Direct196Overflow.AZeroTwelveHighTransfer
