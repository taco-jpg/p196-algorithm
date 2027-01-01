import P196.Direct196Overflow.AZeroZeroResetHighCenter
import P196.Direct196Overflow.AZeroNineRoom
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
Transfer all actual F/E controls through the supplied G1/0 nine corridor.
The first-non9 witness is an input; it is never reselected. The H balance
starts at five, alternates exactly, and is derived to be four at the exit.
Every center alternative and the whole prior actual-history endpoint remain.
-/
namespace Direct196Overflow.AZeroLowNineTransfer
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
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

private theorem maximum_output_high_trap
    (h h' g' : State) (a B : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=B+10) (hg : g'.high=1) :
    a=9 ∧ h.low=0 ∧ h.high=1 ∧
      AZeroAbsorbingHigh.HighTrapped h' g' := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have cap := ht.1
  have bit := ht.2.2.1
  have quo := ht.2.2.2.1
  have em : (a+h.low)%10+h.delay.toNat=B+10 := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have vals : a=9 ∧ h.low=0 ∧ h.high=1 ∧ h'.high=1 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨vals.1,vals.2.1,vals.2.2.1,?_,?_,?_,?_,hg⟩
  all_goals omega

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
  omega

def BridgeZero (g f e : State) : Prop :=
  Ports g 0 0 0 ∧ Ports f 1 1 1 ∧ f.delay.toNat=0 ∧ Ports e 0 0 0

def SixExit (g f e : State) : Prop :=
  Ports g 0 0 1 ∧ f.overflow=1 ∧ f.low=1 ∧ f.high≤1 ∧
    f.delay.toNat=4+f.high ∧ Ports e 0 0 1

def lowBalance (n : Nat) : Nat := if n%2=0 then 5 else 4

private theorem low_balance_properties (n : Nat) :
    4≤lowBalance n ∧ lowBalance n≤5 ∧
      lowBalance (n+1)+lowBalance n=9 := by
  simp only [lowBalance]
  split <;> split <;> omega

theorem low_nine_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (low : LowNine g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=9 ∧ b=9 ∧ c=0 ∧ d=0 ∧ LowNine g' f' e') ∨
    (a=4 ∧ b=9 ∧ c=0 ∧ d=0 ∧ BridgeZero g' f' e') ∨
    (a=6 ∧ b=14 ∧ c=5 ∧ d=11 ∧ SixExit g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,⟨fo,fl,fh⟩,fd,⟨eo,el,eh⟩⟩ := low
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
  rw [fh] at fq
  rw [eh] at eq
  have ge : (a+1)%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl] using gm
  have fe : (b+1)%10=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have arms :
      (a=9 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=0 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=4 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=0 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=6 ∧ b=14 ∧ c=5 ∧ d=11 ∧ g'.high=1 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases arms with nine | four | six
  · left
    refine ⟨nine.1,nine.2.1,nine.2.2.1,nine.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; left
    refine ⟨four.1,four.2.1,four.2.2.1,four.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; right
    refine ⟨six.1,six.2.1,six.2.2.1,six.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

theorem six_exit_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (six : SixExit g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=12 ∧ b=5 ∧ c=10 ∧ d=0 ∧ g'.high=1) ∨
    (a=17 ∧ b=14 ∧ c=10 ∧ d=0 ∧ g'.high=0) := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := six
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
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  rcases bin with zero | eleven <;> omega

theorem actual_six_exit_impossible
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (room : 2*i<N) (small : B=1 ∨ B=2)
    (balance : Balance (actualState (N-1) h i) B) :
    ¬ SixExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) := by
  intro six
  have domain : i<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have arms := six_exit_step _ _ _ _ _ _ _ _ _ _ six
    gt ft et gm fm em (rows.binary i (by omega))
  have upper := balance_output_upper _ _ (h i) B (g i) ht balance hm
  have twelve : g i=12 ∧ (actualState N g (i+1)).high=1 := by
    rcases arms with twelve | seventeen
    · exact ⟨twelve.1,twelve.2.2.2.2⟩
    · omega
  have bTwo : B=2 := by omega
  have b2 : Balance (actualState (N-1) h i) 2 := by
    simpa only [bTwo] using balance
  obtain ⟨hNine,hLo,hHi,trap⟩ := maximum_output_high_trap
    _ _ _ (h i) 2 ht b2 (by simpa using hm.trans twelve.1)
    twelve.2
  have strict : 2*i<N-1 := by
    by_cases strict : 2*i<N-1
    · exact strict
    · have meet : (actualState (N-1) h i).low=
          (actualState (N-1) h i).high := by
        change carry h i=carry h ((N-1)-i)
        congr 1
        omega
      omega
  have nextRoom := reverse_nine_room h (N-1) i rows.hAd strict hLo hHi hNine
  exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
    h g (N-1) N (i+1) rows.hAd rows.gAd (by omega) (by omega)
    (fun j hj => rows.hMap j (by omega))) trap

private theorem balance_five_four_low_trap
    (h h' g' : State) (a : Nat) (step : Transition h a h')
    (balance : Balance h 5) (out : emit h a h'.high=4)
    (gHigh : g'.high=0) :
    a=9 ∧ h.low=1 ∧ h.high=0 ∧ AZeroAbsorbingLow.LowTrapped h' g' := by
  obtain ⟨ho,hl,hh,bal⟩ := balance
  have cap := step.1
  have bit := step.2.2.1
  have quo := step.2.2.2.1
  have equation : (a+h.low)%10+h.delay.toNat=4 := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using out
  have vals : a=9 ∧ h.low=1 ∧ h.high=0 ∧ h'.high=0 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a step
  have nd := growing_delay h h' a step ho
  refine ⟨vals.1,vals.2.1,vals.2.2.1,?_,?_,?_,?_,gHigh⟩
  all_goals omega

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

def ExistingLowNineWitness
    (N start k B : Nat) (h g : Nat → Nat) : Prop :=
  start≤k ∧ 2*k≤N-1 ∧
  (actualState N g k).low=1 ∧ (actualState N g k).high=0 ∧ g k≠9 ∧
  (∀ i, start≤i → i<k → g i=9) ∧
  (B=5 ∨ B=4) ∧ Balance (actualState (N-1) h k) B

theorem actual_low_nine_transfer_to_witness
    (N start k B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5)
    (given : ExistingLowNineWitness N start k B h g) :
    ExistingLowNineWitness N start k B h g ∧
    (∀ i, start≤i → i≤k →
      LowNine (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (lowBalance (i-start))) ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0) ∧ B=lowBalance (k-start) := by
  obtain ⟨sk,kr,kl,kh,kn,prefix,bounds,endBalance⟩ := given
  have walk : ∀ n, start+n≤k →
      LowNine (actualState N g (start+n)) (actualState N f (start+n))
        (actualState (N+1) e (start+n)) ∧
      Balance (actualState (N-1) h (start+n)) (lowBalance n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero,lowBalance,Nat.zero_mod,if_pos rfl] using
        (And.intro low balance)
    | succ n ih =>
      intro nk
      obtain ⟨prevLow,prevBalance⟩ := ih (by omega)
      have domain : start+n<N-1 := by have := rows.hAd.1; omega
      obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
        physical_steps N (start+n) h g f e d rows domain
      have nine := prefix (start+n) (by omega) (by omega)
      have arms := low_nine_step _ _ _ _ _ _ _ _ _ _ prevLow
        gt ft et gm fm em (rows.binary (start+n) (by omega))
      have nextLow : LowNine
          (actualState N g ((start+n)+1))
          (actualState N f ((start+n)+1))
          (actualState (N+1) e ((start+n)+1)) := by
        rcases arms with stay | four | six
        · exact stay.2.2.2.2
        · omega
        · omega
      have properties := low_balance_properties n
      have nextBalance := balance_step _ _ (h (start+n)) (lowBalance n) 9
        ht prevBalance (hm.trans nine) (by omega) (by omega)
      have complement : 9-lowBalance n=lowBalance (n+1) := by omega
      rw [complement] at nextBalance
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using
        (And.intro nextLow nextBalance)
  have wholeWalk : ∀ i, start≤i → i≤k →
      LowNine (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (lowBalance (i-start)) := by
    intro i si ik
    have result := walk (i-start) (by omega)
    have index : start+(i-start)=i := by omega
    simpa only [index] using result
  refine ⟨⟨sk,kr,kl,kh,kn,prefix,bounds,endBalance⟩,wholeWalk,?_,?_⟩
  · intro i si ik
    obtain ⟨atLow,atBalance⟩ := wholeWalk i si (by omega)
    have domain : i<N-1 := by have := rows.hAd.1; omega
    obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
    have arms := low_nine_step _ _ _ _ _ _ _ _ _ _ atLow
      gt ft et gm fm em (rows.binary i (by omega))
    have nine := prefix i si ik
    rcases arms with stay | four | six
    · exact ⟨nine,stay.2.1,stay.2.2.1,stay.2.2.2.1⟩
    · omega
    · omega
  · have atBalance := (wholeWalk k sk (Nat.le_refl k)).2.2.2.2
    have suppliedBalance := endBalance.2.2.2
    omega

end Direct196Overflow.AZeroLowNineTransfer
