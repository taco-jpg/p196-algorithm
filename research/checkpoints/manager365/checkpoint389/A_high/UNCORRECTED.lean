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


private theorem zero_balance_seven
    (h h' : State) (a : Nat) (step : Transition h a h')
    (balance : Balance h 0) (out : emit h a h'.high=7) :
    (a=7 ∧ h'.low=0) ∨ (a=16 ∧ h'.low=1) := by
  have cap := step.1
  have bit := step.2.2.1
  have quotient := step.2.2.2.1
  obtain ⟨overflow,low⟩ := next_fields h h' a step
  have equation : (a+h.low)%10+h.delay.toNat=7 := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false] using out
  have lo := balance.2.1
  have hi := balance.2.2.1
  have bal := balance.2.2.2
  omega

private theorem seven_balance_seven
    (h h' : State) (a : Nat) (step : Transition h a h')
    (balance : Balance h 7) (out : emit h a h'.high=7) :
    (a=0 ∧ h'.low=0) ∨ (a=9 ∧ h.low=1 ∧ h'.low=1) := by
  have cap := step.1
  have bit := step.2.2.1
  have quotient := step.2.2.2.1
  obtain ⟨overflow,low⟩ := next_fields h h' a step
  have equation : (a+h.low)%10+h.delay.toNat=7 := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false] using out
  have lo := balance.2.1
  have hi := balance.2.2.1
  have bal := balance.2.2.2
  omega

def SevenReturnAt (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  k<N/2 ∧
  ZeroTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
  Balance (actualState (N-1) h k) 0 ∧
  g k=7 ∧ f k=14 ∧ e k=5 ∧ d k=11 ∧
  SevenExit (actualState N g (k+1)) (actualState N f (k+1))
    (actualState (N+1) e (k+1)) ∧
  Balance (actualState (N-1) h (k+1)) 7 ∧
  g (k+1)=7 ∧ f (k+1)=14 ∧ e (k+1)=10 ∧ d (k+1)=0 ∧
  carry f (N-(k+1))=1 ∧
  Inlet (actualState N g (k+2)) (actualState N f (k+2))
    (actualState (N+1) e (k+2)) ∧
  Balance (actualState (N-1) h (k+2)) 0

def EvenSevenCenter (N k : Nat) (h g f e : Nat → Nat) : Prop :=
  N=2*k+2 ∧ h k=16 ∧ carry h (k+1)=1 ∧
  inputCenter (N-1) h=some 16 ∧ inputCenter N g=none ∧
  inputCenter N f=none ∧ inputCenter (N+1) e=some 10 ∧
  Ports (actualState N g (k+1)) 0 0 0 ∧
  Ports (actualState N f (k+1)) 1 1 1 ∧
  (actualState N f (k+1)).delay.toNat=5 ∧
  Ports (actualState (N+1) e (k+1)) 0 0 1 ∧
  (actualState (N-1) h k).delay.toNat+carry h k=1

def OddSevenCenter (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  N=2*k+5 ∧ g (k+2)=0 ∧ f (k+2)=0 ∧ e (k+2)=5 ∧ d (k+2)=11 ∧
  inputCenter (N-1) h=none ∧ inputCenter N g=some 0 ∧
  inputCenter N f=some 0 ∧ inputCenter (N+1) e=none ∧
  Ports (actualState N g (k+2)) 0 0 0 ∧
  Ports (actualState N f (k+2)) 1 1 0 ∧
  (actualState N f (k+2)).delay.toNat=4 ∧
  Ports (actualState (N+1) e (k+3)) 0 0 0 ∧
  ((h k=7 ∧ h (k+1)=0 ∧ h (k+2)=0 ∧ carry h (k+1)=0 ∧
      Ports (actualState (N-1) h (k+2)) 1 0 0) ∨
   (h k=16 ∧ h (k+1)=0 ∧ h (k+2)=0 ∧ carry h (k+1)=1 ∧
      Ports (actualState (N-1) h (k+2)) 1 0 0) ∨
   (h k=16 ∧ h (k+1)=9 ∧ h (k+2)=9 ∧ carry h (k+1)=1 ∧
      Ports (actualState (N-1) h (k+2)) 1 1 1)) ∧
  (actualState (N-1) h (k+2)).delay.toNat=0

theorem actual_seven_center_boundary
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N)
    (returned : SevenReturnAt N k h g f e d)
    (noRoom : ¬ 2*(k+3)≤N) :
    FourCenters N h g f e ∧
      (EvenSevenCenter N k h g f e ∨ OddSevenCenter N k h g f e d) := by
  obtain ⟨kr,zero,hb0,g7,f14,e5,d11,seven,hb7,g7',f14',e10,d0,fh1,inlet,hb0'⟩ :=
    returned
  have kDomain : k<N-1 := by omega
  have nextDomain : k+1<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N k h g f e d rows kDomain
  obtain ⟨ht',gt',ft',et',hm',gm',fm',em'⟩ :=
    physical_steps N (k+1) h g f e d rows nextDomain
  have hFirst : (h k=7 ∧ carry h (k+1)=0) ∨
      (h k=16 ∧ carry h (k+1)=1) := by
    simpa only [actualState] using
      zero_balance_seven _ _ (h k) ht hb0 (hm.trans g7)
  have hSecond : (h (k+1)=0 ∧ carry h (k+2)=0) ∨
      (h (k+1)=9 ∧ carry h (k+1)=1 ∧ carry h (k+2)=1) := by
    have result := seven_balance_seven _ _ (h (k+1)) ht' hb7 (hm'.trans g7')
    simpa only [actualState,show k+1+1=k+2 by omega] using result
  have widths : N=2*k+2 ∨ N=2*k+3 ∨ N=2*k+4 ∨ N=2*k+5 := by omega
  refine ⟨actual_four_centers N h g f e d rows,?_⟩
  rcases widths with evenWidth | oddEarly | evenLate | oddWidth
  · have evenH := rows.hAd.2.2.2.2 k kDomain (by omega)
    have h16 : h k=16 := by rcases hFirst with small | large <;> omega
    have hc1 : carry h (k+1)=1 := by rcases hFirst with small | large <;> omega
    have hMod : (N-1)%2=1 := by omega
    have gMod : N%2=0 := by omega
    have eMod : (N+1)%2=1 := by omega
    have hHalf : (N-1)/2=k := by omega
    have eHalf : (N+1)/2=k+1 := by omega
    have fHigh : (actualState N f (k+1)).high=1 := fh1
    have hHigh : (actualState (N-1) h k).high=1 := by
      change carry h ((N-1)-k)=1
      have index : (N-1)-k=k+1 := by omega
      simpa only [index] using hc1
    have fDelay : (actualState N f (k+1)).delay.toNat=5 := by
      have equation := seven.2.2.2.2.1
      omega
    have hBalance := hb0.2.2.2
    have hLow : (actualState (N-1) h k).low=carry h k := rfl
    left
    refine ⟨evenWidth,h16,hc1,?_,?_,?_,?_,seven.1,
      ⟨seven.2.1,seven.2.2.1,fHigh⟩,fDelay,seven.2.2.2.2.2,?_⟩
    · simp only [inputCenter,hMod,Nat.one_ne_zero,if_false,hHalf,h16]
    · simp only [inputCenter,gMod,if_pos rfl]
    · simp only [inputCenter,gMod,if_pos rfl]
    · simp only [inputCenter,eMod,Nat.one_ne_zero,if_false,eHalf,e10]
    · omega
  · have evenG := rows.gAd.2.2.2.2 (k+1) (by omega) (by omega)
    omega
  · have reflected := rows.fAd.2.2.2.1 (k+1) (by omega)
    have index : N-1-(k+1)=k+2 := by omega
    rw [index] at reflected
    have fCenter : f (k+2)=14 := by omega
    have centerDomain : k+2<N-1 := by omega
    obtain ⟨htc,gtc,ftc,etc,hmc,gmc,fmc,emc⟩ :=
      physical_steps N (k+2) h g f e d rows centerDomain
    have inletCases := inlet_step _ _ _ _ _ _ _ _ _ _ inlet
      gtc ftc etc gmc fmc emc (rows.binary (k+2) (by omega))
    rcases inletCases.2.2 with zeroCenter | nineCenter <;> omega
  · have centerDomain : k+2<N-1 := by omega
    obtain ⟨htc,gtc,ftc,etc,hmc,gmc,fmc,emc⟩ :=
      physical_steps N (k+2) h g f e d rows centerDomain
    obtain ⟨eCenter,dCenter,centerCases⟩ := inlet_step _ _ _ _ _ _ _ _ _ _ inlet
      gtc ftc etc gmc fmc emc (rows.binary (k+2) (by omega))
    have evenF := rows.fAd.2.2.2.2 (k+2) (by omega) (by omega)
    have centerZero :
        (actualState N f (k+2)).high=0 ∧ g (k+2)=0 ∧ f (k+2)=0 ∧
        ZeroTail (actualState N g (k+3)) (actualState N f (k+3))
          (actualState (N+1) e (k+3)) := by
      rcases centerCases with zeroCenter | nineCenter
      · simpa only [show k+2+1=k+3 by omega] using zeroCenter
      · omega
    have hReflect := rows.hAd.2.2.2.1 (k+1) (by omega)
    have hIndex : (N-1)-1-(k+1)=k+2 := by omega
    rw [hIndex] at hReflect
    have hMeet : (actualState (N-1) h (k+2)).low=
        (actualState (N-1) h (k+2)).high := by
      change carry h (k+2)=carry h ((N-1)-(k+2))
      congr 1
      omega
    have hOverflow : (actualState (N-1) h (k+2)).overflow=1 := by
      simpa only [actualState] using rows.hEnd1
    have hCenterLow : (actualState (N-1) h (k+2)).low=carry h (k+2) := rfl
    have hTail :
        (h k=7 ∧ h (k+1)=0 ∧ h (k+2)=0 ∧ carry h (k+1)=0 ∧
          Ports (actualState (N-1) h (k+2)) 1 0 0) ∨
        (h k=16 ∧ h (k+1)=0 ∧ h (k+2)=0 ∧ carry h (k+1)=1 ∧
          Ports (actualState (N-1) h (k+2)) 1 0 0) ∨
        (h k=16 ∧ h (k+1)=9 ∧ h (k+2)=9 ∧ carry h (k+1)=1 ∧
          Ports (actualState (N-1) h (k+2)) 1 1 1) := by
      rcases hFirst with small | large
      · rcases hSecond with zeroLast | nineLast
        · exact Or.inl ⟨small.1,zeroLast.1,by omega,small.2,
            hOverflow,by omega,by omega⟩
        · omega
      · rcases hSecond with zeroLast | nineLast
        · exact Or.inr (Or.inl ⟨large.1,zeroLast.1,by omega,large.2,
            hOverflow,by omega,by omega⟩)
        · exact Or.inr (Or.inr ⟨large.1,nineLast.1,by omega,large.2,
            hOverflow,by omega,by omega⟩)
    have hMod : (N-1)%2=0 := by omega
    have gMod : N%2=1 := by omega
    have eMod : (N+1)%2=0 := by omega
    have gHalf : N/2=k+2 := by omega
    have fDelay : (actualState N f (k+2)).delay.toNat=4 := by
      have equation := inlet.2.2.2.2.1
      omega
    have hDelay : (actualState (N-1) h (k+2)).delay.toNat=0 := by
      have equation := hb0'.2.2.2
      omega
    right
    refine ⟨oddWidth,centerZero.2.1,centerZero.2.2.1,eCenter,dCenter,
      ?_,?_,?_,?_,inlet.1,⟨inlet.2.1,inlet.2.2.1,centerZero.1⟩,
      fDelay,centerZero.2.2.2.2.2.2.2.2,hTail,hDelay⟩
    · simp only [inputCenter,hMod,if_pos rfl]
    · simp only [inputCenter,gMod,Nat.one_ne_zero,if_false,gHalf,centerZero.2.1]
    · simp only [inputCenter,gMod,Nat.one_ne_zero,if_false,gHalf,centerZero.2.2.1]
    · simp only [inputCenter,eMod,if_pos rfl]

def SevenContinuation (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  e (k+2)=5 ∧ d (k+2)=11 ∧
    ((carry f (N-(k+2))=0 ∧ g (k+2)=0 ∧ f (k+2)=0 ∧
      ZeroBlock N (k+3) h g f e d) ∨
     (carry f (N-(k+2))=1 ∧ g (k+2)=4 ∧ f (k+2)=9 ∧
      NineBlock N (k+3) h g f e d))

def SevenControl (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  FourCenters N h g f e ∧
    ((2*(k+3)≤N ∧ SevenContinuation N k h g f e d) ∨
     (¬ 2*(k+3)≤N ∧
       (EvenSevenCenter N k h g f e ∨ OddSevenCenter N k h g f e d)))

theorem actual_seven_control
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N)
    (returned : SevenReturnAt N k h g f e d) :
    SevenReturnAt N k h g f e d ∧ SevenControl N k h g f e d := by
  refine ⟨returned,actual_four_centers N h g f e d rows,?_⟩
  by_cases room : 2*(k+3)≤N
  · obtain ⟨_kr,_zero,_hb0,_g7,_f14,_e5,_d11,_seven,_hb7,
      _g7',_f14',_e10,_d0,_fh1,inlet,balance⟩ := returned
    have next := actual_inlet_blocks N (k+2) h g f e d rows
      (by simpa only [show k+2+1=k+3 by omega] using room) inlet balance
    left
    refine ⟨room,?_⟩
    simpa only [SevenContinuation,show k+2+1=k+3 by omega] using next
  · exact Or.inr ⟨room,(actual_seven_center_boundary N k h g f e d rows
      size returned room).2⟩


def CenteredZeroBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ k≤N/2 ∧
    (∀ i, start≤i → i<k →
      g i=0 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      ZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) 0) ∧
    ZeroTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 0 ∧
    (k=N/2 ∨ (SevenReturnAt N k h g f e d ∧ SevenControl N k h g f e d))

theorem actual_centered_zero_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N)
    (given : ResolvedZeroBlock N start h g f e d) :
    ResolvedZeroBlock N start h g f e d ∧ CenteredZeroBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,sk,kr,prefix,zero,balance,arms⟩ := given
  refine ⟨k,sk,kr,prefix,zero,balance,?_⟩
  rcases arms with terminal | seven
  · exact Or.inl terminal
  · obtain ⟨strict,g7,f14,e5,d11,sevenNext,hb7,g7',f14',e10,d0,fh1,inlet,hb0⟩ :=
      seven
    have returned : SevenReturnAt N k h g f e d :=
      ⟨strict,zero,balance,g7,f14,e5,d11,sevenNext,hb7,
        g7',f14',e10,d0,fh1,inlet,hb0⟩
    exact Or.inr (actual_seven_control N k h g f e d rows size returned)

def ControlledNineBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧ HighSuccessor N (k+1) h g f e d

theorem actual_controlled_nine_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N)
    (given : NineBlock N start h g f e d) :
    NineBlock N start h g f e d ∧ ControlledNineBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance⟩ := given
  have nextRoom : 2*(k+1)≤N := by
    by_cases room : 2*(k+1)≤N
    · exact room
    · have width : N=2*k+1 := by omega
      have parity := rows.fAd.2.2.2.2 k (by omega) (by omega)
      omega
  exact ⟨k,sk,kr,odd,prefix,g14,f9,e0,d0,high,balance,
    actual_high_successor_control N (k+1) h g f e d rows size nextRoom high balance⟩

def HighCenterResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  ResolvedResetData t L m d e f ∧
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
      ControlledNineBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)))

theorem actual_supplied_high_center_reset
    (t L m : Nat) (d e f : Nat → Nat)
    (given : ResolvedResetData t L m d e f) :
    HighCenterResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨g,h,history,outcome,arms⟩ := given
  refine ⟨g,h,history,outcome,?_⟩
  have rows := outcome.1
  have room := outcome.2.1
  have size : 3≤L-1 := by omega
  rcases arms with zero | nine
  · exact Or.inl ⟨zero.1,zero.2.1,zero.2.2.1,
      (actual_centered_zero_block (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)
        rows size zero.2.2.2).2⟩
  · exact Or.inr ⟨nine.1,nine.2.1,nine.2.2.1,
      (actual_controlled_nine_block (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)
        rows size nine.2.2.2).2⟩

theorem actual_first_hit_reset_high_center
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      ResolvedResetData t L m d e f → HighCenterResetData t L m d e f) := by
  have old := actual_first_hit_reset_exit_refinement t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_high_center_reset t L m d e f given

end Direct196Overflow.AZeroZeroResetHighCenter
