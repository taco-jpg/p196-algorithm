import P196.Direct196Overflow.AZeroZeroResetExitConsumers
import P196.Direct196Overflow.AZeroNineRunBalance

/-!
Successor controls and genuine center boundaries for the SAME four physical
rows. The low/high orientation is retained literally. A balance-five
successor is never supplied to a balance-four theorem. Every old endpoint
remains a first conjunct; no global orbit exclusion is asserted.
-/
namespace Direct196Overflow.AZeroZeroResetHighCenter
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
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

def LowNine (g f e : State) : Prop :=
  Ports g 0 1 0 ∧ Ports f 1 1 1 ∧ f.delay.toNat=0 ∧ Ports e 0 0 0

def HighSeven (g f e : State) : Prop :=
  Ports g 0 1 1 ∧ f.overflow=1 ∧ f.low=1 ∧ f.high≤1 ∧
    f.delay.toNat=4+f.high ∧ Ports e 0 0 1

theorem high_tail_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (high : HighTail g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b)
    (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d)
    (bin : d=0 ∨ d=11) :
    (a=14 ∧ b=9 ∧ c=0 ∧ d=0 ∧ LowNine g' f' e') ∨
    (a=16 ∧ b=14 ∧ c=5 ∧ d=11 ∧ HighSeven g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,⟨fo,fl,fh⟩,fd,⟨eo,el,eh⟩⟩ := high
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
  have alternatives :
      (a=14 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=0 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=16 ∧ b=14 ∧ c=5 ∧ d=11 ∧ g'.high=1 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  obtain ⟨ng,nl⟩ := next_fields g g' a gt
  obtain ⟨nf,fl'⟩ := next_fields f f' b ft
  obtain ⟨ne,el'⟩ := next_fields e e' c et
  have nd := growing_delay f f' b ft fo
  rcases alternatives with fourteen | sixteen
  · left
    refine ⟨fourteen.1,fourteen.2.1,fourteen.2.2.1,
      fourteen.2.2.2.1,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right
    refine ⟨sixteen.1,sixteen.2.1,sixteen.2.2.1,
      sixteen.2.2.2.1,⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

theorem actual_high_tail_successor
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : i<N-1)
    (high : HighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 9) :
    (g i=14 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
      LowNine (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) ∧
      Balance (actualState (N-1) h (i+1)) 5) ∨
    (g i=16 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧
      HighSeven (actualState N g (i+1)) (actualState N f (i+1))
        (actualState (N+1) e (i+1)) ∧
      Balance (actualState (N-1) h (i+1)) 7) := by
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows room
  have arms := high_tail_step _ _ _ _ _ _ _ _ _ _ high
    gt ft et gm fm em (rows.binary i (by omega))
  rcases arms with fourteen | sixteen
  · have next := balance_step _ _ (h i) 9 14 ht balance
      (hm.trans fourteen.1) (by decide) (by decide)
    exact Or.inl ⟨fourteen.1,fourteen.2.1,fourteen.2.2.1,
      fourteen.2.2.2.1,fourteen.2.2.2.2,by simpa only [Nat.reduceSub] using next⟩
  · have next := balance_step _ _ (h i) 9 16 ht balance
      (hm.trans sixteen.1) (by decide) (by decide)
    exact Or.inr ⟨sixteen.1,sixteen.2.1,sixteen.2.2.1,
      sixteen.2.2.2.1,sixteen.2.2.2.2,by simpa only [Nat.reduceSub] using next⟩

def FourCenters (N : Nat) (h g f e : Nat → Nat) : Prop :=
  Terminal (actualState (N-1) h ((N-1)/2)) (inputCenter (N-1) h) ∧
  Terminal (actualState N g (N/2)) (inputCenter N g) ∧
  Terminal (actualState N f (N/2)) (inputCenter N f) ∧
  Terminal (actualState (N+1) e ((N+1)/2)) (inputCenter (N+1) e)

theorem actual_four_centers
    (N : Nat) (h g f e d : Nat → Nat) (rows : PhysicalSuffix N h g f e d) :
    FourCenters N h g f e :=
  ⟨actual_terminal _ _ rows.hAd,actual_terminal _ _ rows.gAd,
    actual_terminal _ _ rows.fAd,actual_terminal _ _ rows.eAd⟩

def LowNineExit (N start : Nat) (h g : Nat → Nat) : Prop :=
  ∃ k B, start≤k ∧ 2*k≤N-1 ∧
    (actualState N g k).low=1 ∧ (actualState N g k).high=0 ∧ g k≠9 ∧
    (∀ i, start≤i → i<k → g i=9) ∧
    (B=5 ∨ B=4) ∧ Balance (actualState (N-1) h k) B

theorem actual_low_nine_exit
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : 2*start≤N-1)
    (low : LowNine (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 5) :
    LowNineExit N start h g := by
  have width : (N-1)+1=N := by have := rows.hAd.1; omega
  have gAd : Admissible ((N-1)+1) g := by simpa only [width] using rows.gAd
  have columns : ∀ i, i<(N-1)+1 → g i=nextColumns h (N-1) i := by
    intro i hi
    exact (rows.hMap i (by omega)).symm
  obtain ⟨k,B,sk,kr,kl,kh,kn,prefix,alternatives,lo,hi,bal⟩ :=
    AZeroNineRunBalance.actual_first_non_nine_exit_with_balance
      h g (N-1) start 5 rows.hAd gAd columns rows.hEnd1 room
      (by simpa only [width] using low.1.2.1)
      (by simpa only [width] using low.1.2.2)
      (by decide) (by decide) balance.2.2.2
  refine ⟨k,B,sk,kr,by simpa only [width] using kl,
    by simpa only [width] using kh,kn,prefix,?_,?_,?_,?_,bal⟩
  · rcases alternatives with same | complement
    · exact Or.inl same
    · exact Or.inr (by omega)
  · simpa only [actualState] using rows.hEnd1
  · change carry h k≤1
    exact carry_bounded h (N-1) rows.hAd.2.2.1 k (by omega)
  · change carry h ((N-1)-k)≤1
    exact carry_bounded h (N-1) rows.hAd.2.2.1 ((N-1)-k) (by omega)

def HighSuccessor (N i : Nat) (h g f e d : Nat → Nat) : Prop :=
  FourCenters N h g f e ∧
    ((g i=14 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
       LowNine (actualState N g (i+1)) (actualState N f (i+1))
         (actualState (N+1) e (i+1)) ∧
       Balance (actualState (N-1) h (i+1)) 5 ∧
       (N=2*i ∨ (2*(i+1)≤N-1 ∧ LowNineExit N (i+1) h g))) ∨
     (g i=16 ∧ f i=14 ∧ e i=5 ∧ d i=11 ∧
       HighSeven (actualState N g (i+1)) (actualState N f (i+1))
         (actualState (N+1) e (i+1)) ∧
       Balance (actualState (N-1) h (i+1)) 7 ∧ 2*(i+1)≤N))

theorem actual_high_successor_control
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N) (room : 2*i≤N)
    (high : HighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (balance : Balance (actualState (N-1) h i) 9) :
    HighSuccessor N i h g f e d := by
  have domain : i<N-1 := by omega
  have arms := actual_high_tail_successor N i h g f e d rows domain high balance
  refine ⟨actual_four_centers N h g f e d rows,?_⟩
  rcases arms with fourteen | sixteen
  · left
    refine ⟨fourteen.1,fourteen.2.1,fourteen.2.2.1,
      fourteen.2.2.2.1,fourteen.2.2.2.2.1,fourteen.2.2.2.2.2,?_⟩
    by_cases further : 2*(i+1)≤N-1
    · exact Or.inr ⟨further,actual_low_nine_exit N (i+1) h g f e d rows
        further fourteen.2.2.2.2.1 fourteen.2.2.2.2.2⟩
    · have oddImpossible : N≠2*i+1 := by
        intro width
        have even := rows.fAd.2.2.2.2 i (by omega) (by omega)
        have value := fourteen.2.1
        omega
      have nextMeetingImpossible : N≠2*i+2 := by
        intro width
        have meeting : (actualState N g (i+1)).low=
            (actualState N g (i+1)).high := by
          change carry g (i+1)=carry g (N-(i+1))
          congr 1
          omega
        have lo := fourteen.2.2.2.2.1.1.2.1
        have hi := fourteen.2.2.2.2.1.1.2.2
        omega
      exact Or.inl (by omega)
  · right
    refine ⟨sixteen.1,sixteen.2.1,sixteen.2.2.1,
      sixteen.2.2.2.1,sixteen.2.2.2.2.1,sixteen.2.2.2.2.2,?_⟩
    have evenImpossible : N≠2*i := by
      intro width
      have overflow : carry f (2*i)=1 := by simpa only [width] using rows.fEnd1
      have center := even_center_overflow f i overflow
      have image := rows.fMap i (by omega)
      rw [width] at image
      have value := sixteen.2.2.1
      omega
    have oddImpossible : N≠2*i+1 := by
      intro width
      have meeting : (actualState (N+1) e (i+1)).low=
          (actualState (N+1) e (i+1)).high := by
        change carry e (i+1)=carry e ((N+1)-(i+1))
        congr 1
        omega
      have lo := sixteen.2.2.2.2.1.2.2.2.2.2.2.1
      have hi := sixteen.2.2.2.2.1.2.2.2.2.2.2.2
      omega
    omega

end Direct196Overflow.AZeroZeroResetHighCenter
