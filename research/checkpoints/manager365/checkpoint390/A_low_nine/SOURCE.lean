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


def LowNineExitAt (N start k B : Nat) (h g f e d : Nat → Nat) : Prop :=
  ExistingLowNineWitness N start k B h g ∧ B=4 ∧ (k-start)%2=1 ∧
  (∀ i, start≤i → i≤k →
    LowNine (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
    Balance (actualState (N-1) h i) (lowBalance (i-start))) ∧
  (∀ i, start≤i → i<k → g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0) ∧
  g k=4 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
  BridgeZero (actualState N g (k+1)) (actualState N f (k+1))
    (actualState (N+1) e (k+1)) ∧
  Balance (actualState (N-1) h (k+1)) 0 ∧ 2*(k+1)≤N ∧ FourCenters N h g f e

theorem actual_low_nine_exit_at_witness
    (N start k B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5)
    (given : ExistingLowNineWitness N start k B h g) :
    LowNineExitAt N start k B h g f e d := by
  obtain ⟨retained,walk,values,phase⟩ :=
    actual_low_nine_transfer_to_witness N start k B h g f e d rows low balance given
  obtain ⟨sk,kr,kl,kh,kn,prefix,bounds,endBalance⟩ := given
  have atLow := (walk k sk (Nat.le_refl k)).1
  have domain : k<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows domain
  have arms := low_nine_step _ _ _ _ _ _ _ _ _ _ atLow
    gt ft et gm fm em (rows.binary k (by omega))
  have four : g k=4 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
      BridgeZero (actualState N g (k+1)) (actualState N f (k+1))
        (actualState (N+1) e (k+1)) := by
    rcases arms with nine | four | six
    · exact False.elim (kn nine.1)
    · exact four
    · have nextBalance := balance_step _ _ (h k) B 6 ht endBalance
        (hm.trans six.1) (by omega) (by omega)
      have nextRoom : 2*(k+1)<N := by
        by_cases room : 2*(k+1)<N
        · exact room
        · have widths : N=2*k+1 ∨ N=2*k+2 := by omega
          rcases widths with odd | even
          · have center : N-1=2*k := by omega
            have centered := actual_H_even_center_balance N k B h g f e d rows
              center endBalance
            omega
          · have meeting : (actualState N g (k+1)).low=
                (actualState N g (k+1)).high := by
              change carry g (k+1)=carry g (N-(k+1))
              congr 1
              omega
            have ports := six.2.2.2.2.1
            have lo := ports.2.1
            have hi := ports.2.2
            omega
      have small : 6-B=1 ∨ 6-B=2 := by omega
      exact False.elim ((actual_six_exit_impossible N (k+1) (6-B)
        h g f e d rows nextRoom small nextBalance) six.2.2.2.2)
  have notFive : B≠5 := by
    intro bFive
    have b5 : Balance (actualState (N-1) h k) 5 := by
      simpa only [bFive] using endBalance
    obtain ⟨hNine,hLo,hHi,trap⟩ := balance_five_four_low_trap
      _ _ _ (h k) ht b5 (hm.trans four.1) four.2.2.2.2.1.2.2
    have strict : 2*k<N-1 := by
      by_cases strict : 2*k<N-1
      · exact strict
      · have meeting : (actualState (N-1) h k).low=
            (actualState (N-1) h k).high := by
          change carry h k=carry h ((N-1)-k)
          congr 1
          omega
        omega
    have nextRoom := AZeroNineRoom.actual_nine_advances_room
      h (N-1) k rows.hAd strict hLo hHi hNine
    exact (AZeroActualDualTrap.physical_successor_avoids_low_trap
      h g (N-1) N (k+1) rows.hAd rows.gAd (by omega) (by omega)
      (fun i hi => rows.hMap i (by omega))) trap
  have bFour : B=4 := by omega
  have odd : (k-start)%2=1 := by
    have phi : lowBalance (k-start)=4 := by omega
    have remainder := Nat.mod_lt (k-start) (by decide : 0<2)
    unfold lowBalance at phi
    split at phi <;> omega
  have b4 : Balance (actualState (N-1) h k) 4 := by
    simpa only [bFour] using endBalance
  have nextBalance := balance_step _ _ (h k) 4 4 ht b4
    (hm.trans four.1) (by decide) (by decide)
  have nextRoom : 2*(k+1)≤N := by
    by_cases room : 2*(k+1)≤N
    · exact room
    · have width : N=2*k+1 := by omega
      have parity := rows.fAd.2.2.2.2 k (by omega) (by omega)
      have value := four.2.1
      omega
  exact ⟨retained,bFour,odd,walk,values,four.1,four.2.1,
    four.2.2.1,four.2.2.2.1,four.2.2.2.2,
    by simpa only [Nat.sub_self] using nextBalance,nextRoom,
    actual_four_centers N h g f e d rows⟩

theorem bridge_zero_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (bridge : BridgeZero g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b) (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d) (bin : d=0 ∨ d=11) :
    (a=4 ∧ b=9 ∧ c=0 ∧ d=0 ∧ NineTail g' f' e') ∨
    (a=7 ∧ b=14 ∧ c=5 ∧ d=11 ∧ SevenExit g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,⟨fo,fl,fh⟩,fd,⟨eo,el,eh⟩⟩ := bridge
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
  have ge : a%10+(a+g'.high)%10=b := by
    simpa only [emit,go,if_pos rfl,gl,Nat.add_zero] using gm
  have fe : (b+1)%10=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have arms :
      (a=4 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=1 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=7 ∧ b=14 ∧ c=5 ∧ d=11 ∧ g'.high=0 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases arms with four | seven
  · left
    refine ⟨four.1,four.2.1,four.2.2.1,four.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    refine ⟨seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega


def LowNineTerminal (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  N=2*(k+1) ∧ h k=0 ∧ g (k+1)=4 ∧ f (k+1)=9 ∧ e (k+1)=0 ∧ d (k+1)=0 ∧
  inputCenter (N-1) h=some 0 ∧ inputCenter N g=none ∧
  inputCenter N f=none ∧ inputCenter (N+1) e=some 0 ∧
  BridgeZero (actualState N g (k+1)) (actualState N f (k+1))
    (actualState (N+1) e (k+1)) ∧
  Balance (actualState (N-1) h (k+1)) 0 ∧ FourCenters N h g f e

theorem actual_low_nine_terminal
    (N start k B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (exit : LowNineExitAt N start k B h g f e d)
    (center : N=2*(k+1)) : LowNineTerminal N k h g f e d := by
  obtain ⟨given,bFour,odd,walk,values,g4,f9,e0,d0,bridge,hb0,room,centers⟩ := exit
  have sk := given.1
  have kr := given.2.1
  have positive : 0<k := by omega
  have domain : k<N-1 := by omega
  have nextDomain : k+1<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows domain
  have b4 : Balance (actualState (N-1) h k) 4 := by
    have supplied := given.2.2.2.2.2.2.2
    simpa only [bFour] using supplied
  have hCases : h k=0 ∨ h k=9 := by
    have cap := ht.1
    have bit := ht.2.2.1
    have quo := ht.2.2.2.1
    have lo := b4.2.1
    have hi := b4.2.2.1
    have bal := b4.2.2.2
    have equation : (h k+(actualState (N-1) h k).low)%10+
        (actualState (N-1) h k).delay.toNat=4 := by
      simpa only [emit,b4.1,Nat.one_ne_zero,if_false] using hm.trans g4
    omega
  have hParity := rows.hAd.2.2.2.2 k domain (by omega)
  have hZero : h k=0 := by rcases hCases with zero | nine <;> omega
  have gReflect := rows.gAd.2.2.2.1 k (by omega)
  have fReflect := rows.fAd.2.2.2.1 k (by omega)
  have reflectedIndex : N-1-k=k+1 := by omega
  rw [reflectedIndex] at gReflect fReflect
  have gFour : g (k+1)=4 := by omega
  have fNine : f (k+1)=9 := by omega
  obtain ⟨ht',gt',ft',et',hm',gm',fm',em'⟩ :=
    physical_steps N (k+1) h g f e d rows nextDomain
  have arms := bridge_zero_step _ _ _ _ _ _ _ _ _ _ bridge
    gt' ft' et' gm' fm' em' (rows.binary (k+1) (by omega))
  have output : e (k+1)=0 ∧ d (k+1)=0 := by
    rcases arms with four | seven
    · exact ⟨four.2.2.1,four.2.2.2.1⟩
    · omega
  have hMod : (N-1)%2=1 := by omega
  have gMod : N%2=0 := by omega
  have eMod : (N+1)%2=1 := by omega
  have hHalf : (N-1)/2=k := by omega
  have eHalf : (N+1)/2=k+1 := by omega
  refine ⟨center,hZero,gFour,fNine,output.1,output.2,
    ?_,?_,?_,?_,bridge,hb0,centers⟩
  · simp only [inputCenter,hMod,Nat.one_ne_zero,if_false,hHalf,hZero]
  · simp only [inputCenter,gMod,if_pos rfl]
  · simp only [inputCenter,gMod,if_pos rfl]
  · simp only [inputCenter,eMod,Nat.one_ne_zero,if_false,eHalf,output.1]

def BridgeInterior (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  (g j=4 ∧ f j=9 ∧ e j=0 ∧ d j=0 ∧
    NineTail (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 4 ∧ 2*(j+1)<N) ∨
  (g j=7 ∧ f j=14 ∧ e j=5 ∧ d j=11 ∧
    SevenExit (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    Balance (actualState (N-1) h (j+1)) 7 ∧
    2*(j+1)≤N ∧ j+1<N-1)

theorem actual_bridge_interior
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*j<N)
    (bridge : BridgeZero (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (balance : Balance (actualState (N-1) h j) 0) :
    BridgeInterior N j h g f e d := by
  have positive : 0<j := by
    have fl : carry f j=1 := bridge.2.1.2.1
    by_cases zero : j=0
    · have impossible : (0 : Nat)=1 := by simpa only [zero,carry] using fl
      omega
    · omega
  have domain : j<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N j h g f e d rows domain
  have arms := bridge_zero_step _ _ _ _ _ _ _ _ _ _ bridge
    gt ft et gm fm em (rows.binary j (by omega))
  rcases arms with four | seven
  · have hb := balance_step _ _ (h j) 0 4 ht balance
      (hm.trans four.1) (by decide) (by decide)
    have weak : 2*(j+1)≤N := by
      by_cases weak : 2*(j+1)≤N
      · exact weak
      · have width : N=2*j+1 := by omega
        have parity := rows.fAd.2.2.2.2 j (by omega) (by omega)
        have value := four.2.1
        omega
    have strict : 2*(j+1)<N := by
      by_cases strict : 2*(j+1)<N
      · exact strict
      · have meeting : (actualState N g (j+1)).low=
            (actualState N g (j+1)).high := by
          change carry g (j+1)=carry g (N-(j+1))
          congr 1
          omega
        have lo := four.2.2.2.2.1.2.1
        have hi := four.2.2.2.2.1.2.2
        omega
    exact Or.inl ⟨four.1,four.2.1,four.2.2.1,four.2.2.2.1,
      four.2.2.2.2,by simpa only [Nat.sub_zero] using hb,strict⟩
  · have hb := balance_step _ _ (h j) 0 7 ht balance
      (hm.trans seven.1) (by decide) (by decide)
    have weak : 2*(j+1)≤N := by
      by_cases weak : 2*(j+1)≤N
      · exact weak
      · have width : N=2*j+1 := by omega
        have parity := rows.gAd.2.2.2.2 j (by omega) (by omega)
        have value := seven.1
        omega
    exact Or.inr ⟨seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,
      seven.2.2.2.2,by simpa only [Nat.sub_zero] using hb,weak,by omega⟩

def CompleteLowNineAt
    (N start k B : Nat) (h g f e d : Nat → Nat) : Prop :=
  LowNineExitAt N start k B h g f e d ∧
  ((N=2*(k+1) ∧ LowNineTerminal N k h g f e d) ∨
   (2*(k+1)<N ∧ BridgeInterior N (k+1) h g f e d))

theorem actual_complete_low_nine_at_witness
    (N start k B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5)
    (given : ExistingLowNineWitness N start k B h g) :
    CompleteLowNineAt N start k B h g f e d := by
  have exit := actual_low_nine_exit_at_witness N start k B h g f e d
    rows low balance given
  refine ⟨exit,?_⟩
  have retainedExit := exit
  obtain ⟨_given,_bFour,_odd,_walk,_values,_g4,_f9,_e0,_d0,bridge,hb0,room,_centers⟩ :=
    exit
  by_cases center : N=2*(k+1)
  · exact Or.inl ⟨center,actual_low_nine_terminal N start k B h g f e d rows retainedExit center⟩
  · have strict : 2*(k+1)<N := by omega
    exact Or.inr ⟨strict,actual_bridge_interior N (k+1) h g f e d rows strict bridge hb0⟩


def ResolvedLowNineExit (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k B, CompleteLowNineAt N start k B h g f e d

theorem actual_supplied_low_nine_exit
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5)
    (given : LowNineExit N start h g) :
    LowNineExit N start h g ∧ ResolvedLowNineExit N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,B,witness⟩ := given
  exact ⟨k,B,actual_complete_low_nine_at_witness N start k B h g f e d
    rows low balance witness⟩

def ResolvedHighSuccessor (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  HighSuccessor N i h g f e d ∧
  (FourCenters N h g f e ∧
    ((g i=14 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
       LowNine (actualState N g (i+1)) (actualState N f (i+1))
         (actualState (N+1) e (i+1)) ∧
       Balance (actualState (N-1) h (i+1)) 5 ∧
       (N=2*i ∨ (2*(i+1)≤N-1 ∧ ResolvedLowNineExit N (i+1) h g f e d))) ∨
     (g i=16 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧
       HighSeven (actualState N g (i+1)) (actualState N f (i+1))
         (actualState (N+1) e (i+1)) ∧
       Balance (actualState (N-1) h (i+1)) 7 ∧ 2*(i+1)≤N)))

theorem actual_supplied_high_successor
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : HighSuccessor N i h g f e d) :
    ResolvedHighSuccessor N i h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨centers,arms⟩ := given
  refine ⟨centers,?_⟩
  rcases arms with fourteen | sixteen
  · obtain ⟨g14,f9,e0,d0,low,balance,roomCases⟩ := fourteen
    left
    refine ⟨g14,f9,e0,d0,low,balance,?_⟩
    rcases roomCases with center | corridor
    · exact Or.inl center
    · exact Or.inr ⟨corridor.1,
        (actual_supplied_low_nine_exit N (i+1) h g f e d rows
          low balance corridor.2).2⟩
  · exact Or.inr sixteen

def CompletedControlledNineBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧ ResolvedHighSuccessor N (k+1) h g f e d

theorem actual_completed_controlled_nine
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : ControlledNineBlock N start h g f e d) :
    ControlledNineBlock N start h g f e d ∧ CompletedControlledNineBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,successor⟩ := given
  exact ⟨k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,
    actual_supplied_high_successor N (k+1) h g f e d rows successor⟩

def CompletedLowNineData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  HighCenterResetData t L m d e f ∧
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
      CompletedControlledNineBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L))))

theorem actual_supplied_completed_low_nine
    (t L m : Nat) (d e f : Nat → Nat)
    (given : HighCenterResetData t L m d e f) :
    CompletedLowNineData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨retained,g,h,history,outcome,arms⟩ := given
  refine ⟨retained,g,h,history,outcome,?_⟩
  have rows := outcome.1
  rcases arms with zero | nine
  · exact Or.inl zero
  · exact Or.inr ⟨nine.1,nine.2.1,nine.2.2.1,
      (actual_completed_controlled_nine (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)
        rows nine.2.2.2).2⟩

theorem actual_first_hit_completed_low_nine
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      HighCenterResetData t L m d e f → CompletedLowNineData t L m d e f) := by
  have old := actual_first_hit_reset_high_center t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_completed_low_nine t L m d e f given

end Direct196Overflow.AZeroLowNineTransfer
