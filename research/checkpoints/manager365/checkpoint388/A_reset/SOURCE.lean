import P196.Direct196Overflow.AZeroThirteenSameHistory
import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroNineBalance
import P196.Direct196Overflow.AZeroActualDualTrap
import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
Original zero-reset suffix controls. The current G ports are 0/0, not the
older 1/0 nine-run interface. Every successor field below comes from the
literal original Transition. This preliminary source is uncompiled.
-/
namespace Direct196Overflow.AZeroZeroResetSuffix
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

def Ports (s : State) (overflow low high : Nat) : Prop :=
  s.overflow = overflow ∧ s.low = low ∧ s.high = high

def Inlet (g f e : State) : Prop :=
  Ports g 0 0 0 ∧ f.overflow = 1 ∧ f.low = 1 ∧ f.high ≤ 1 ∧
    f.delay.toNat = 4 + f.high ∧ Ports e 0 1 0

def ZeroTail (g f e : State) : Prop :=
  Ports g 0 0 0 ∧ f.overflow = 1 ∧ f.low = 0 ∧ f.high ≤ 1 ∧
    f.delay.toNat = f.high ∧ Ports e 0 0 0

def NineTail (g f e : State) : Prop :=
  Ports g 0 0 1 ∧ Ports f 1 1 1 ∧ f.delay.toNat = 0 ∧ Ports e 0 0 0

def HighTail (g f e : State) : Prop :=
  Ports g 0 1 1 ∧ Ports f 1 1 1 ∧ f.delay.toNat = 0 ∧ Ports e 0 0 0

def TwoExit (g f e : State) : Prop :=
  Ports g 0 0 1 ∧ f.overflow = 1 ∧ f.low = 0 ∧ f.high ≤ 1 ∧
    f.delay.toNat = 5 + f.high ∧ Ports e 0 0 1

def SevenExit (g f e : State) : Prop :=
  Ports g 0 0 0 ∧ f.overflow = 1 ∧ f.low = 1 ∧ f.high ≤ 1 ∧
    f.delay.toNat = 4 + f.high ∧ Ports e 0 0 1

def Balance (h : State) (B : Nat) : Prop :=
  h.overflow = 1 ∧ h.low ≤ 1 ∧ h.high ≤ 1 ∧
    h.delay.toNat + h.low = B + h.high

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

/-- The two genuine inlet arms, with all successor cuts retained. -/
theorem inlet_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (hin : Inlet g f e)
    (hg : Transition g a g') (hf : Transition f b f')
    (he : Transition e c e')
    (hgf : emit g a g'.high = b)
    (hfe : emit f b f'.high = c)
    (hed : emit e c e'.high = d)
    (hbin : d = 0 ∨ d = 11) :
    c = 5 ∧ d = 11 ∧
      ((f.high = 0 ∧ a = 0 ∧ b = 0 ∧ ZeroTail g' f' e') ∨
       (f.high = 1 ∧ a = 4 ∧ b = 9 ∧ NineTail g' f' e')) := by
  obtain ⟨⟨gg,gl,gh⟩,fg,fl,fb,fd,⟨eg,el,eh⟩⟩ := hin
  have ga := hg.1
  have gb := hg.2.2.1
  have fa := hf.1
  have fb' := hf.2.2.1
  have ea := he.1
  have eb := he.2.2.1
  have gq := hg.2.2.2.1
  have fq := hf.2.2.2.1
  have eq := he.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : a%10+(a+g'.high)%10=b := by
    simpa only [emit,gg,if_pos rfl,gl,Nat.add_zero] using hgf
  have fe : (b+1)%10+(4+f.high)=c := by
    simpa only [emit,fg,Nat.one_ne_zero,if_false,fl,fd] using hfe
  have ee : (c+1)%10+(c+e'.high)%10=d := by
    simpa only [emit,eg,if_pos rfl,el] using hed
  have ce : c=5 ∧ d=11 ∧ e'.high=0 := by
    rcases hbin with hd0 | hd11 <;> omega
  obtain ⟨gc,lc⟩ := next_fields g g' a hg
  obtain ⟨fc,lf⟩ := next_fields f f' b hf
  obtain ⟨ec,le⟩ := next_fields e e' c he
  have df := growing_delay f f' b hf fg
  refine ⟨ce.1,ce.2.1,?_⟩
  by_cases hzero : f.high=0
  · have vals : a=0 ∧ b=0 ∧ g'.high=0 := by omega
    left
    refine ⟨hzero,vals.1,vals.2.1,⟨?_,?_,?_⟩,?_,?_,fb',?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · have vals : f.high=1 ∧ a=4 ∧ b=9 ∧ g'.high=1 ∧ f'.high=1 := by omega
    right
    refine ⟨vals.1,vals.2.1,vals.2.2.1,⟨?_,?_,?_⟩,
      ⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

/-- A zero-reset interval has exactly two nonzero exits. Neither is
discarded, and the original F reflected bit is retained in the delay. -/
theorem zero_tail_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (hin : ZeroTail g f e)
    (hg : Transition g a g') (hf : Transition f b f')
    (he : Transition e c e')
    (hgf : emit g a g'.high = b)
    (hfe : emit f b f'.high = c)
    (hed : emit e c e'.high = d)
    (hbin : d = 0 ∨ d = 11) :
    (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f.high=0 ∧ ZeroTail g' f' e') ∨
    (a=2 ∧ b=5 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ TwoExit g' f' e') ∨
    (a=7 ∧ b=14 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ SevenExit g' f' e') := by
  obtain ⟨⟨gg,gl,gh⟩,fg,fl,fb,fd,⟨eg,el,eh⟩⟩ := hin
  have ga := hg.1
  have gb := hg.2.2.1
  have fa := hf.1
  have fb' := hf.2.2.1
  have ea := he.1
  have eb := he.2.2.1
  have gq := hg.2.2.2.1
  have fq := hf.2.2.2.1
  have eq := he.2.2.2.1
  rw [gh] at gq
  rw [eh] at eq
  have ge : a%10+(a+g'.high)%10=b := by
    simpa only [emit,gg,if_pos rfl,gl,Nat.add_zero] using hgf
  have fe : b%10+f.high=c := by
    simpa only [emit,fg,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using hfe
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eg,if_pos rfl,el,Nat.add_zero] using hed
  obtain ⟨gc,lc⟩ := next_fields g g' a hg
  obtain ⟨fc,lf⟩ := next_fields f f' b hf
  obtain ⟨ec,le⟩ := next_fields e e' c he
  have df := growing_delay f f' b hf fg
  have alternatives :
      (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f.high=0 ∧ g'.high=0 ∧ e'.high=0) ∨
      (a=2 ∧ b=5 ∧ c=5 ∧ d=11 ∧ f.high=0 ∧ g'.high=1 ∧ e'.high=1) ∨
      (a=7 ∧ b=14 ∧ c=5 ∧ d=11 ∧ f.high=1 ∧ g'.high=0 ∧ e'.high=1) := by
    rcases hbin with hd0 | hd11 <;> omega
  rcases alternatives with hz | ht | hs
  · left
    refine ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb',?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; left
    refine ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb',?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; right
    refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb',?_,⟨?_,?_,?_⟩⟩
    all_goals omega

/-- The new nine-control is G0/1. Its exits are derived from the same
three transitions, before the earlier H row removes either exit. -/
theorem nine_tail_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (hin : NineTail g f e)
    (hg : Transition g a g') (hf : Transition f b f')
    (he : Transition e c e')
    (hgf : emit g a g'.high = b)
    (hfe : emit f b f'.high = c)
    (hed : emit e c e'.high = d)
    (hbin : d = 0 ∨ d = 11) :
    (a=9 ∧ b=9 ∧ c=0 ∧ d=0 ∧ NineTail g' f' e') ∨
    (a=14 ∧ b=9 ∧ c=0 ∧ d=0 ∧ HighTail g' f' e') ∨
    (a=17 ∧ b=14 ∧ c=5 ∧ d=11 ∧
      Ports g' 0 1 0 ∧ f'.overflow=1 ∧ f'.low=1 ∧ f'.high≤1 ∧
      f'.delay.toNat=4+f'.high ∧ Ports e' 0 0 1) := by
  obtain ⟨⟨gg,gl,gh⟩,⟨fg,fl,fh⟩,fd,⟨eg,el,eh⟩⟩ := hin
  have ga := hg.1
  have gb := hg.2.2.1
  have fa := hf.1
  have fb' := hf.2.2.1
  have ea := he.1
  have eb := he.2.2.1
  have gq := hg.2.2.2.1
  have fq := hf.2.2.2.1
  have eq := he.2.2.2.1
  rw [gh] at gq
  rw [fh] at fq
  rw [eh] at eq
  have ge : a%10+(a+g'.high)%10=b := by
    simpa only [emit,gg,if_pos rfl,gl,Nat.add_zero] using hgf
  have fe : (b+1)%10=c := by
    simpa only [emit,fg,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using hfe
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eg,if_pos rfl,el,Nat.add_zero] using hed
  obtain ⟨gc,lc⟩ := next_fields g g' a hg
  obtain ⟨fc,lf⟩ := next_fields f f' b hf
  obtain ⟨ec,le⟩ := next_fields e e' c he
  have df := growing_delay f f' b hf fg
  have alternatives :
      (a=9 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=1 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=14 ∧ b=9 ∧ c=0 ∧ d=0 ∧ g'.high=1 ∧ f'.high=1 ∧ e'.high=0) ∨
      (a=17 ∧ b=14 ∧ c=5 ∧ d=11 ∧ g'.high=0 ∧ e'.high=1) := by
    rcases hbin with hd0 | hd11 <;> omega
  rcases alternatives with hn | hh | hs
  · left
    refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; left
    refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,
      ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
    all_goals omega
  · right; right
    refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb',?_,⟨?_,?_,?_⟩⟩
    all_goals omega

/-- Reuse the original balance theorem, including the coefficient9 aliases. -/
theorem balance_step
    (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high = y) (hlo : B ≤ y) (hhi : y ≤ B+9) :
    Balance h' (y-B) := by
  obtain ⟨ho,hl,hh,hbal⟩ := hb
  have heq : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  obtain ⟨lowEq,nextEq⟩ := AZeroNineBalance.bounded_output_balance
    a h'.high h.low h.high h.delay.toNat B y ht.1 ht.2.2.1 hl
    ht.2.2.2.1 hbal heq hlo hhi
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨by omega,by omega,ht.2.2.1,?_⟩
  omega

/-- Local zero padding is compatible with both original center parities.
This is a suffix-language fact, not an original196 occurrence witness. -/
def zeroState (overflow : Nat) : State :=
  ⟨overflow,0,0,if overflow=0 then -1 else 0,true⟩

theorem zero_padding_step (overflow : Nat) :
    Transition (zeroState overflow) 0 (zeroState overflow) ∧
    emit (zeroState overflow) 0 (zeroState overflow).high = 0 := by
  constructor
  · simp [Transition,zeroState,nextState]
  · simp [emit,zeroState]

theorem zero_padding_both_centers (overflow : Nat) :
    Terminal (zeroState overflow) none ∧
    Terminal (zeroState overflow) (some 0) := by
  simp [Terminal,zeroState]

theorem zero_padding_full_path (overflow n : Nat) :
    (∀ i, i<n →
      Transition (zeroState overflow) 0 (zeroState overflow) ∧
      emit (zeroState overflow) 0 (zeroState overflow).high=0) ∧
    Terminal (zeroState overflow) none ∧
    Terminal (zeroState overflow) (some 0) := by
  exact ⟨fun _ _ => zero_padding_step overflow,zero_padding_both_centers overflow⟩


/-- SAME original rows, including the shifted growing widths. -/
structure PhysicalSuffix (N : Nat) (h g f e d : Nat → Nat) : Prop where
  hAd : Admissible (N-1) h
  gAd : Admissible N g
  fAd : Admissible N f
  eAd : Admissible (N+1) e
  hEnd : carry h (N-1)=1
  gEnd : carry g N=0
  fEnd : carry f N=1
  eEnd : carry e (N+1)=0
  hMap : ∀ i, i<N → nextColumns h (N-1) i=g i
  gMap : ∀ i, i<N → nextColumns g N i=f i
  fMap : ∀ i, i<N+1 → nextColumns f N i=e i
  eMap : ∀ i, i<N+1 → nextColumns e (N+1) i=d i
  binary : ∀ i, i<N+1 → d i=0 ∨ d i=11

/-- All four original accepting paths retain their genuine terminal
conditions, including their actual even/odd centers. -/
theorem physical_accepting_paths (N : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) :
    Accepts (N-1) h (actualState (N-1) h) ∧
    Accepts N g (actualState N g) ∧
    Accepts N f (actualState N f) ∧
    Accepts (N+1) e (actualState (N+1) e) := by
  exact ⟨actual_accepts _ _ rows.hAd,actual_accepts _ _ rows.gAd,
    actual_accepts _ _ rows.fAd,actual_accepts _ _ rows.eAd⟩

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

/-- Unlike the old low1/high0 theorem, these are the supplied low0/high1
ports. The proof uses the original quotient and same-row center parity. -/
theorem reverse_nine_ports
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q) (hi : i<N)
    (hl : (actualState N q i).low=0)
    (hh : (actualState N q i).high=1) (hq : q i=9) :
    (actualState N q (i+1)).low=0 ∧ (actualState N q (i+1)).high=1 := by
  have ht := actual_transition_full N q ha i hi
  have lo : (actualState N q (i+1)).low=0 := by
    simpa only [nextState,hl,hq,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low ht.2.2.2.2
  have bit := ht.2.2.1
  have quo := ht.2.2.2.1.trans hh
  exact ⟨lo,by omega⟩

theorem reverse_nine_room
    (q : Nat → Nat) (N i : Nat) (ha : Admissible N q)
    (hr : 2*i<N)
    (hl : (actualState N q i).low=0)
    (hh : (actualState N q i).high=1) (hq : q i=9) :
    2*(i+1)<N := by
  obtain ⟨lo,hi⟩ := reverse_nine_ports q N i ha (by omega) hl hh hq
  by_cases room : 2*(i+1)<N
  · exact room
  · have widths : N=2*i+1 ∨ N=2*i+2 := by omega
    rcases widths with odd | even
    · have parity := ha.2.2.2.2 i (by omega) (by omega)
      omega
    · have meet : (actualState N q (i+1)).low=
          (actualState N q (i+1)).high := by
        change carry q (i+1)=carry q (N-(i+1))
        congr 1
        omega
      omega

/-- First actual non9, using the strictly decreasing physical remainder
N-start. This does not select a different row or a different carry path. -/
theorem reverse_first_non_nine
    (q : Nat → Nat) (N start : Nat) (ha : Admissible N q)
    (hr : 2*start<N)
    (hl : (actualState N q start).low=0)
    (hh : (actualState N q start).high=1) :
    ∃ k, start≤k ∧ 2*k<N ∧
      (actualState N q k).low=0 ∧ (actualState N q k).high=1 ∧
      q k≠9 ∧ ∀ i, start≤i → i<k → q i=9 := by
  have aux : ∀ n i, N-i=n → 2*i<N →
      (actualState N q i).low=0 → (actualState N q i).high=1 →
      ∃ k, i≤k ∧ 2*k<N ∧
        (actualState N q k).low=0 ∧ (actualState N q k).high=1 ∧
        q k≠9 ∧ ∀ x, i≤x → x<k → q x=9 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hn room lo hi
      by_cases nine : q i=9
      · have nextRoom := reverse_nine_room q N i ha room lo hi nine
        obtain ⟨nextLo,nextHi⟩ :=
          reverse_nine_ports q N i ha (by omega) lo hi nine
        have decrease : N-(i+1)<n := by omega
        obtain ⟨k,ik,kr,kl,kh,kn,kprefix⟩ :=
          ih (N-(i+1)) decrease (i+1) rfl nextRoom nextLo nextHi
        refine ⟨k,by omega,kr,kl,kh,kn,?_⟩
        intro x ix xk
        by_cases same : x=i
        · simpa only [same] using nine
        · exact kprefix x (by omega) xk
      · refine ⟨i,Nat.le_refl _,room,lo,hi,nine,?_⟩
        intro x ix xi
        omega
  exact aux (N-start) start rfl hr hl hh

def nineBalance (n : Nat) : Nat := if n%2=0 then 4 else 5

private theorem nine_balance_properties (n : Nat) :
    4≤nineBalance n ∧ nineBalance n≤5 ∧
    nineBalance (n+1)+nineBalance n=9 := by
  simp only [nineBalance]
  split <;> split <;> omega

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
  omega

private theorem balance_four_fourteen_trap
    (h h' g' : State) (a : Nat)
    (ht : Transition h a h') (hb : Balance h 4)
    (he : emit h a h'.high=14) (hg : g'.high=1) :
    a=9 ∧ h.low=0 ∧ h.high=1 ∧
      AZeroAbsorbingHigh.HighTrapped h' g' := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have cap := ht.1
  have bit := ht.2.2.1
  have quo := ht.2.2.2.1
  have em : (a+h.low)%10+h.delay.toNat=14 := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have vals : a=9 ∧ h.low=0 ∧ h.high=1 ∧ h'.high=1 := by omega
  obtain ⟨no,nl⟩ := next_fields h h' a ht
  have nd := growing_delay h h' a ht ho
  refine ⟨vals.1,vals.2.1,vals.2.2.1,?_,?_,?_,?_,hg⟩
  all_goals omega

/-- The complete new G0/1 nine block has an odd number of9s and leaves
through G14. The G17 exit and the balance4/G14 exit are both excluded by
the SAME earlier H row, not by a cast to the older nine-run interface. -/
theorem actual_nine_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (hr : 2*start<N)
    (hn : NineTail (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (hb : Balance (actualState (N-1) h start) 4) :
    ∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
      (∀ i, start≤i → i<k →
        g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
          (actualState (N+1) e i) ∧
        Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
      g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
      HighTail (actualState N g (k+1)) (actualState N f (k+1))
        (actualState (N+1) e (k+1)) ∧
      Balance (actualState (N-1) h (k+1)) 9 := by
  obtain ⟨k,sk,kr,kl,kh,kn,prefix⟩ :=
    reverse_first_non_nine g N start rows.gAd hr hn.1.2.1 hn.1.2.2
  have walk : ∀ n, start+n≤k →
      NineTail (actualState N g (start+n)) (actualState N f (start+n))
        (actualState (N+1) e (start+n)) ∧
      Balance (actualState (N-1) h (start+n)) (nineBalance n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero,nineBalance,Nat.zero_mod,if_pos rfl] using (And.intro hn hb)
    | succ n ih =>
      intro nk
      obtain ⟨prevN,prevB⟩ := ih (by omega)
      have domain : start+n<N-1 := by have := rows.hAd.1; omega
      obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
        physical_steps N (start+n) h g f e d rows domain
      have gn := prefix (start+n) (by omega) (by omega)
      have cases := nine_tail_step _ _ _ _ _ _ _ _ _ _ prevN
        gt ft et gm fm em (rows.binary (start+n) (by omega))
      have nextN : NineTail
          (actualState N g ((start+n)+1))
          (actualState N f ((start+n)+1))
          (actualState (N+1) e ((start+n)+1)) := by
        rcases cases with stay | leave | high
        · exact stay.2.2.2.2
        · omega
        · omega
      have bounds := nine_balance_properties n
      have nextB := balance_step _ _ (h (start+n)) (nineBalance n) 9
        ht prevB (hm.trans gn) (by omega) (by omega)
      have opposite : 9-nineBalance n=nineBalance (n+1) := by omega
      rw [opposite] at nextB
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using (And.intro nextN nextB)
  have join : start+(k-start)=k := by omega
  obtain ⟨atN,atB⟩ := walk (k-start) (by omega)
  rw [join] at atN atB
  have domain : k<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N k h g f e d rows domain
  have exits := nine_tail_step _ _ _ _ _ _ _ _ _ _ atN
    gt ft et gm fm em (rows.binary k (by omega))
  have bounds := nine_balance_properties (k-start)
  have upper := balance_output_upper _ _ (h k) (nineBalance (k-start)) (g k)
    ht atB hm
  have leave :
      g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
      HighTail (actualState N g (k+1)) (actualState N f (k+1))
        (actualState (N+1) e (k+1)) := by
    rcases exits with stay | fourteen | seventeen
    · exact False.elim (kn stay.1)
    · exact fourteen
    · omega
  have notFour : nineBalance (k-start)≠4 := by
    intro eqFour
    have bFour : Balance (actualState (N-1) h k) 4 := by simpa only [eqFour] using atB
    obtain ⟨hNine,hLo,hHi,trap⟩ := balance_four_fourteen_trap
      _ _ _ (h k) ht bFour (hm.trans leave.1) leave.2.2.2.2.1.2.2
    have hroom : 2*k<N-1 := by
      have weak : 2*k≤N-1 := by omega
      by_cases strict : 2*k<N-1
      · exact strict
      · have meet : (actualState (N-1) h k).low=
            (actualState (N-1) h k).high := by
          change carry h k=carry h ((N-1)-k)
          congr 1
          omega
        omega
    have nextRoom := reverse_nine_room h (N-1) k rows.hAd hroom hLo hHi hNine
    exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
      h g (N-1) N (k+1) rows.hAd rows.gAd (by omega) (by omega)
      (fun i hi => rows.hMap i (by omega))) trap
  have isFive : nineBalance (k-start)=5 := by omega
  have odd : (k-start)%2=1 := by
    have rem := Nat.mod_lt (k-start) (by decide : 0<2)
    unfold nineBalance at notFour
    split at notFour <;> omega
  have nextB := balance_step _ _ (h k) 5 14 ht
    (by simpa only [isFive] using atB) (hm.trans leave.1) (by decide) (by decide)
  refine ⟨k,sk,kr,odd,?_,leave.1,leave.2.1,leave.2.2.1,
    leave.2.2.2.1,leave.2.2.2.2,?_⟩
  · intro i si ik
    obtain ⟨ni,bi⟩ := walk (i-start) (by omega)
    have eqi : start+(i-start)=i := by omega
    rw [eqi] at ni bi
    exact ⟨prefix i si ik,ni,bi⟩
  · simpa only [Nat.reduceSub] using nextB


def ZeroBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ k≤N/2 ∧
    (∀ i, start≤i → i<k →
      g i=0 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      ZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) 0) ∧
    ZeroTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 0 ∧
    (k=N/2 ∨ (k<N/2 ∧
      ((g k=2 ∧ f k=5 ∧ e k=5 ∧ d k=11 ∧
        TwoExit (actualState N g (k+1)) (actualState N f (k+1))
          (actualState (N+1) e (k+1)) ∧
        Balance (actualState (N-1) h (k+1)) 2) ∨
       (g k=7 ∧ f k=14 ∧ e k=5 ∧ d k=11 ∧
        SevenExit (actualState N g (k+1)) (actualState N f (k+1))
          (actualState (N+1) e (k+1)) ∧
        Balance (actualState (N-1) h (k+1)) 7))))

/-- The entire zero block, stopping at an actual nonzero exit or the
actual G/F half-width. The measure is N/2-start; the center is not omitted. -/
theorem actual_zero_block
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hr : start≤N/2)
    (hz : ZeroTail (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (hb : Balance (actualState (N-1) h start) 0) :
    ZeroBlock N start h g f e d := by
  have aux : ∀ n i, N/2-i=n → i≤N/2 →
      ZeroTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) →
      Balance (actualState (N-1) h i) 0 →
      ZeroBlock N i h g f e d := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hn room zero bal
      by_cases center : i=N/2
      · refine ⟨i,Nat.le_refl _,room,?_,zero,bal,Or.inl center⟩
        intro x ix xi
        omega
      · have strict : i<N/2 := by omega
        have domain : i<N-1 := by have := rows.hAd.1; omega
        obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
          physical_steps N i h g f e d rows domain
        have cases := zero_tail_step _ _ _ _ _ _ _ _ _ _ zero
          gt ft et gm fm em (rows.binary i (by omega))
        rcases cases with stay | two | seven
        · have nextB := balance_step _ _ (h i) 0 0 ht bal
            (hm.trans stay.1) (by decide) (by decide)
          have nextB0 : Balance (actualState (N-1) h (i+1)) 0 := by
            simpa only [Nat.sub_zero] using nextB
          have decrease : N/2-(i+1)<n := by omega
          obtain ⟨k,ik,kr,kp,kz,kb,ke⟩ :=
            ih (N/2-(i+1)) decrease (i+1) rfl (by omega)
              stay.2.2.2.2.2 nextB0
          refine ⟨k,by omega,kr,?_,kz,kb,ke⟩
          intro x ix xk
          by_cases same : x=i
          · subst x
            exact ⟨stay.1,stay.2.1,stay.2.2.1,stay.2.2.2.1,zero,bal⟩
          · exact kp x (by omega) xk
        · have nextB := balance_step _ _ (h i) 0 2 ht bal
            (hm.trans two.1) (by decide) (by decide)
          refine ⟨i,Nat.le_refl _,room,?_,zero,bal,Or.inr ⟨strict,Or.inl ?_⟩⟩
          · intro x ix xi
            omega
          · exact ⟨two.1,two.2.1,two.2.2.1,two.2.2.2.1,
              two.2.2.2.2.2,by simpa only [Nat.sub_zero] using nextB⟩
        · have nextB := balance_step _ _ (h i) 0 7 ht bal
            (hm.trans seven.1) (by decide) (by decide)
          refine ⟨i,Nat.le_refl _,room,?_,zero,bal,Or.inr ⟨strict,Or.inr ?_⟩⟩
          · intro x ix xi
            omega
          · exact ⟨seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,
              seven.2.2.2.2.2,by simpa only [Nat.sub_zero] using nextB⟩
  exact aux (N/2-start) start rfl hr hz hb

def NineBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ 2*k<N ∧ (k-start)%2=1 ∧
    (∀ i, start≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-start))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9

/-- Derive the inlet from actual adjacent coefficients and actual cuts.
The earlier H balance is supplied by the same H16/G7 predecessor step. -/
theorem actual_reset_inlet
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (hj : 2≤j) (hroom : j<N-1)
    (glo : carry g j=0) (ghi : carry g (N-j)=0)
    (fprev : f (j-1)=14) (eprev : e (j-1)=10)
    (eprevprev : e (j-2)=5) (hprev : h (j-2)=16)
    (hlo : carry h (j-2)=1) (gprev : g (j-1)=7) :
    Inlet (actualState N g j) (actualState N f j)
      (actualState (N+1) e j) ∧ Balance (actualState (N-1) h j) 0 := by
  have fj : j-1+1=j := by omega
  have ej : j-2+1=j-1 := by omega
  have gPorts : Ports (actualState N g j) 0 0 0 := ⟨rows.gEnd,glo,ghi⟩
  have fb := carry_bounded f N rows.fAd.2.2.1 (j-1) (by omega)
  have fbit := carry_bounded f N rows.fAd.2.2.1 (N-j) (by omega)
  have flow : carry f j=1 := by
    have eq : carry f ((j-1)+1)=(f (j-1)+carry f (j-1))/10 := rfl
    rw [fj,fprev] at eq
    omega
  have ft := actual_transition_full N f rows.fAd (j-1) (by omega)
  have fdelay := growing_delay _ _ (f (j-1)) ft rows.fEnd
  rw [fj,fprev] at fdelay
  have fdelay' : (actualState N f j).delay.toNat=
      4+(actualState N f j).high := by
    change (actualState N f j).delay.toNat=4+carry f (N-j)
    change (actualState N f j).delay.toNat=(14+carry f (N-j))%10 at fdelay
    omega
  have ebit := carry_bounded e (N+1) rows.eAd.2.2.1 (j-2) (by omega)
  have eprevLow : carry e (j-1)=0 := by
    have eq : carry e ((j-2)+1)=(e (j-2)+carry e (j-2))/10 := rfl
    rw [ej,eprevprev] at eq
    omega
  have elow : carry e j=1 := by
    have eq : carry e ((j-1)+1)=(e (j-1)+carry e (j-1))/10 := rfl
    rw [fj,eprev,eprevLow] at eq
    exact eq
  have ehighBit := carry_bounded e (N+1) rows.eAd.2.2.1 (N+1-j) (by omega)
  have eemit := (actual_emit_full (N+1) e rows.eAd (j-1) (by omega)).trans
    (rows.eMap (j-1) (by omega))
  have eemit' : (10+carry e (N+1-j))%10=d (j-1) := by
    simpa only [emit,actualState,rows.eEnd,if_pos rfl,eprev,eprevLow,
      fj,Nat.add_zero,Nat.reduceMod,Nat.zero_add] using eemit
  have ehigh : carry e (N+1-j)=0 := by
    have bin := rows.binary (j-1) (by omega)
    rcases bin with hz | he <;> omega
  have hbit := carry_bounded h (N-1) rows.hAd.2.2.1 ((N-1)-(j-1)) (by omega)
  have ht := actual_transition_full (N-1) h rows.hAd (j-2) (by omega)
  have hd := growing_delay _ _ (h (j-2)) ht rows.hEnd
  have hl := (next_fields _ _ _ ht).2
  rw [ej,hprev] at hd hl
  change carry h (j-1)=(16+carry h (j-2))/10 at hl
  rw [hlo] at hl
  have middleB : Balance (actualState (N-1) h (j-1)) 7 := by
    refine ⟨rows.hEnd,by change carry h (j-1)≤1; omega,hbit,?_⟩
    change (actualState (N-1) h (j-1)).delay.toNat+
      carry h (j-1)=7+carry h ((N-1)-(j-1))
    change (actualState (N-1) h (j-1)).delay.toNat=
      (16+carry h ((N-1)-(j-1)))%10 at hd
    omega
  have ht' := actual_transition_full (N-1) h rows.hAd (j-1) (by omega)
  have hm' := ((actual_emit_full (N-1) h rows.hAd (j-1) (by omega)).trans
    (rows.hMap (j-1) (by omega))).trans gprev
  have endB := balance_step _ _ (h (j-1)) 7 7 ht' middleB hm' (by decide) (by decide)
  rw [fj] at endB
  refine ⟨⟨gPorts,rows.fEnd,flow,fbit,fdelay',⟨rows.eEnd,elow,ehigh⟩⟩,?_⟩
  simpa only [Nat.sub_self] using endB

/-- A complete, physically indexed suffix block. The low arm may terminate
at the true center or leave through2/7; the high arm has an odd9 run and
the forced14 exit. These are not assertions of original196 reachability. -/
theorem actual_inlet_blocks
    (N j : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (room : 2*(j+1)≤N)
    (hin : Inlet (actualState N g j) (actualState N f j)
      (actualState (N+1) e j))
    (hb : Balance (actualState (N-1) h j) 0) :
    e j=5 ∧ d j=11 ∧
      ((carry f (N-j)=0 ∧ g j=0 ∧ f j=0 ∧
        ZeroBlock N (j+1) h g f e d) ∨
       (carry f (N-j)=1 ∧ g j=4 ∧ f j=9 ∧
        NineBlock N (j+1) h g f e d)) := by
  have domain : j<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N j h g f e d rows domain
  obtain ⟨eFive,dEleven,arms⟩ := inlet_step _ _ _ _ _ _ _ _ _ _ hin
    gt ft et gm fm em (rows.binary j (by omega))
  refine ⟨eFive,dEleven,?_⟩
  rcases arms with zero | nine
  · have nb := balance_step _ _ (h j) 0 0 ht hb
      (hm.trans zero.2.1) (by decide) (by decide)
    left
    refine ⟨zero.1,zero.2.1,zero.2.2.1,?_⟩
    exact actual_zero_block N (j+1) h g f e d rows (by omega)
      zero.2.2.2 (by simpa only [Nat.sub_zero] using nb)
  · have nb := balance_step _ _ (h j) 0 4 ht hb
      (hm.trans nine.2.1) (by decide) (by decide)
    have strict : 2*(j+1)<N := by
      by_cases hs : 2*(j+1)<N
      · exact hs
      · have meet : (actualState N g (j+1)).low=
            (actualState N g (j+1)).high := by
          change carry g (j+1)=carry g (N-(j+1))
          congr 1
          omega
        have lo := nine.2.2.2.1.2.1
        have hi := nine.2.2.2.1.2.2
        omega
    right
    refine ⟨nine.1,nine.2.1,nine.2.2.1,?_⟩
    exact actual_nine_block N (j+1) h g f e d rows strict nine.2.2.2
      (by simpa only [Nat.sub_zero] using nb)


/-- Reuse the exact existing high-tail interface after its genuine fields
have been derived. No coefficient-only phase cast is made. -/
theorem actual_high_tail_inputs
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hi : i<N)
    (high : HighTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i)) : g i=14 ∨ g i=16 := by
  exact AZeroBinaryTailForcing.terminal_three_inputs_public
    _ _ _ _ _ _ _ _ _ _
    (actual_transition_full _ _ rows.gAd i hi)
    (actual_transition_full _ _ rows.fAd i hi)
    (actual_transition_full _ _ rows.eAd i (by omega))
    ((actual_emit_full _ _ rows.gAd i hi).trans (rows.gMap i hi))
    ((actual_emit_full _ _ rows.fAd i hi).trans (rows.fMap i (by omega)))
    ((actual_emit_full _ _ rows.eAd i (by omega)).trans (rows.eMap i (by omega)))
    high.1 ⟨high.2.1.1,high.2.1.2.1,high.2.1.2.2,high.2.2.1⟩
    high.2.2.2 (rows.binary i (by omega))

private theorem canonical_step_columns
    (u K L : Nat) (f e : Nat → Nat)
    (hf : Canonical (orbit 196 u) f K)
    (he : Canonical (orbit 196 (u + 1)) e L) :
    ∀ i, i < L →
      nextColumns (columnSum f K) K i = columnSum e L i := by
  obtain ⟨g,hg,hrep⟩ := FoldedDecimal.representation_next
    (orbit 196 u) f (columnSum f K) K hf (fun _ _ => rfl)
  change Canonical (orbit 196 (u + 1)) g
    (nextWidth (columnSum f K) K) at hg
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg he
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem source_tail (r : Nat → Nat) (m a : Nat)
    (hp : wordPrefix r (m + 5) = ZeroGapA.source m a) :
    r (m + 3) = 5 ∧ r (m + 4) = a := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 3) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,a]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 4) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 4) 0 = a := by
      change (List.replicate m 0 ++ [5,a]).getD (m + 1) 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- Whole selected original G/H history, with its original general width. -/
def SelectedResetHistory (t N m : Nat) (f g h : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-3)) g N ∧
  carry (columnSum g N) N = 0 ∧
  wordPrefix (columnSum g N) (m+3) =
    [7,7] ++ List.replicate (m+1) 0 ∧
  Canonical (orbit 196 (t-4)) h (N-1) ∧
  carry (columnSum h (N-1)) (N-1) = 1 ∧
  wordPrefix (columnSum h (N-1)) (m+3) =
    [16] ++ List.replicate (m+2) 9 ∧
  (∀ j, j < N → nextColumns (columnSum g N) N j =
    columnSum f N j) ∧
  (∀ j, j < N → nextColumns (columnSum h (N-1)) (N-1) j =
    columnSum g N j) ∧
  columnSum g N (m+3) = 7 ∧
  columnSum g N (m+4) = 7 ∧
  carry (columnSum g N) (m+3) = 0 ∧
  carry (columnSum g N) (m+4) = 0 ∧
  carry (columnSum g N) (m+5) = 0 ∧
  carry (columnSum g N) (N-(m+3)) = 0 ∧
  carry (columnSum g N) (N-1-(m+3)) = 0 ∧
  carry (columnSum g N) (N-1-(m+4)) = 0 ∧
  columnSum h (N-1) (m+2) = 9 ∧
  carry (columnSum h (N-1)) (m+3) = 1

def SuffixOutcome (N j : Nat) (h g f e d : Nat → Nat) : Prop :=
  PhysicalSuffix N h g f e d ∧ 2*(j+1)≤N ∧
  Accepts (N-1) h (actualState (N-1) h) ∧
  Accepts N g (actualState N g) ∧
  Accepts N f (actualState N f) ∧
  Accepts (N+1) e (actualState (N+1) e) ∧
  Inlet (actualState N g j) (actualState N f j) (actualState (N+1) e j) ∧
  Balance (actualState (N-1) h j) 0 ∧ e j=5 ∧ d j=11 ∧
  ((carry f (N-j)=0 ∧ g j=0 ∧ f j=0 ∧ ZeroBlock N (j+1) h g f e d) ∨
   (carry f (N-j)=1 ∧ g j=4 ∧ f j=9 ∧ NineBlock N (j+1) h g f e d)) ∧
  (∀ i, i<N →
    HighTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) →
    g i=14 ∨ g i=16)

def ActualResetSuffixData
    (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)


/-- The supplied actual E/F witnesses are retained. The older G/H
supplier is called once and its entire original history is returned. -/
theorem actual_selected_reset_suffix
    (t L m : Nat) (d e f : Nat → Nat)
    (ht : 105≤t) (hwidth : 2*m+13≤L)
    (hd : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hf : Canonical (orbit 196 (t-2)) f (L-1))
    (hce : carry (columnSum e L) L=0)
    (hcf : carry (columnSum f (L-1)) (L-1)=1)
    (hsource : wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10)
    (hrow : wordPrefix (columnSum f (L-1)) (m+5)=
      ZeroGapASecond.join [14,14,0] m 0 [14,14])
    (hc : carry (columnSum d L) L=1)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ActualResetSuffixData t L m d e f := by
  let N := L-1
  have hNL : N+1=L := by dsimp only [N]; omega
  have width : 2*(m+6)≤N := by dsimp only [N]; omega
  have old := AZeroFollowerZero.actual_tail_fourteens_history
    (t-2) N m 14 14 f (by omega) (by omega) hf hrow
    (Or.inr rfl) (Or.inr rfl)
  simp only [show t-2-1=t-3 by omega,show t-2-2=t-4 by omega] at old
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,_a14,_b14,
    gSeven,gNextSeven,gLow,gNextLow,gInnerLow,
    gHigh,gNextHigh,gInnerHigh,hNine,hLow⟩ := old
  let qH := columnSum h (N-1)
  let qG := columnSum g N
  let qF := columnSum f N
  let qE := columnSum e L
  let qD := columnSum d L
  have hAd : Admissible (N-1) qH := NormalizationBridge.canonical_admissible _ _ _ hh
  have gAd : Admissible N qG := NormalizationBridge.canonical_admissible _ _ _ hg
  have fAd : Admissible N qF := NormalizationBridge.canonical_admissible _ _ _ hf
  have eAd : Admissible L qE := NormalizationBridge.canonical_admissible _ _ _ he
  have fe := canonical_step_columns (t-2) N L f e hf
    (by simpa only [show t-2+1=t-1 by omega] using he)
  have ed := canonical_step_columns (t-1) L L e d he
    (by simpa only [show t-1+1=t by omega] using hd)
  have hpalStep : Palindrome (step (value d L)) := by
    rw [hd.2.2.2]
    exact hpal
  have binary : ∀ i, i<L → qD i=0 ∨ qD i=11 :=
    ((step_palindrome_iff_overflow d L hd.1 hd.2.1 hd.2.2.1 hc).mp hpalStep).2
  have rows : PhysicalSuffix N qH qG qF qE qD := by
    refine ⟨hAd,gAd,fAd,?_,hch,hcg,hcf,?_,hhg,hgf,?_,?_,?_⟩
    · simpa only [hNL] using eAd
    · simpa only [hNL] using hce
    · simpa only [hNL] using fe
    · simpa only [hNL] using ed
    · simpa only [hNL] using binary
  have hSixteen : qH (m+3)=16 := by
    exact (AZeroEarlierSeven.overflow_seven_next_lower
      qH (N-1) (m+3) hAd (by omega) (by omega) hch
      (by simpa only [show m+3-1=m+2 by omega] using hNine)
      hLow ((hhg (m+3) (by omega)).trans gSeven)).1
  obtain ⟨eFive,eTen⟩ := source_tail qE m 10 hsource
  have fFourteen := (tail_values qF m 14 14 hrow).2
  have inlet := actual_reset_inlet N (m+5) qH qG qF qE qD rows
    (by omega) (by omega) gInnerLow
    (by simpa only [show N-1-(m+4)=N-(m+5) by omega] using gInnerHigh)
    (by simpa only [show m+5-1=m+4 by omega] using fFourteen)
    (by simpa only [show m+5-1=m+4 by omega] using eTen)
    (by simpa only [show m+5-2=m+3 by omega] using eFive)
    (by simpa only [show m+5-2=m+3 by omega] using hSixteen)
    (by simpa only [show m+5-2=m+3 by omega] using hLow)
    (by simpa only [show m+5-1=m+4 by omega] using gNextSeven)
  have paths := physical_accepting_paths N qH qG qF qE qD rows
  have blocks := actual_inlet_blocks N (m+5) qH qG qF qE qD rows
    (by omega) inlet.1 inlet.2
  refine ⟨g,h,?_,rows,?_,paths.1,paths.2.1,paths.2.2.1,paths.2.2.2,
    inlet.1,inlet.2,blocks.1,blocks.2.1,blocks.2.2,?_⟩
  · exact ⟨hg,hcg,hpg,hh,hch,hph,hgf,hhg,gSeven,gNextSeven,
      gLow,gNextLow,gInnerLow,gHigh,gNextHigh,gInnerHigh,hNine,hLow⟩
  · omega
  · exact fun i hi high => actual_high_tail_inputs N i qH qG qF qE qD rows hi high

/-- Whole previous endpoint first, then an all-width implication for any
supplied SAME follower-zero tuple. The original seven inputs are unchanged.
Neither the terminal zero arm nor the2/7 exits nor the later high-tail
continuation is asserted impossible. -/
theorem actual_first_hit_reset_suffix
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      ActualResetSuffixData t L m d e f) := by
  have old := AZeroThirteenSameHistory.actual_first_hit_thirteen_refinement
    t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f width he hf ce cf source row
  have late := FirstHitClock105.palindrome_successor_late t hpal
  exact actual_selected_reset_suffix t L m d e f late width hcan he hf
    ce cf source row hc hfirst hpal

end Direct196Overflow.AZeroZeroResetSuffix

#print axioms Direct196Overflow.AZeroZeroResetSuffix.Ports
#print axioms Direct196Overflow.AZeroZeroResetSuffix.Inlet
#print axioms Direct196Overflow.AZeroZeroResetSuffix.ZeroTail
#print axioms Direct196Overflow.AZeroZeroResetSuffix.NineTail
#print axioms Direct196Overflow.AZeroZeroResetSuffix.HighTail
#print axioms Direct196Overflow.AZeroZeroResetSuffix.TwoExit
#print axioms Direct196Overflow.AZeroZeroResetSuffix.SevenExit
#print axioms Direct196Overflow.AZeroZeroResetSuffix.Balance
#print axioms Direct196Overflow.AZeroZeroResetSuffix.inlet_step
#print axioms Direct196Overflow.AZeroZeroResetSuffix.zero_tail_step
#print axioms Direct196Overflow.AZeroZeroResetSuffix.nine_tail_step
#print axioms Direct196Overflow.AZeroZeroResetSuffix.balance_step
#print axioms Direct196Overflow.AZeroZeroResetSuffix.zeroState
#print axioms Direct196Overflow.AZeroZeroResetSuffix.zero_padding_step
#print axioms Direct196Overflow.AZeroZeroResetSuffix.zero_padding_both_centers
#print axioms Direct196Overflow.AZeroZeroResetSuffix.zero_padding_full_path
#print axioms Direct196Overflow.AZeroZeroResetSuffix.PhysicalSuffix
#print axioms Direct196Overflow.AZeroZeroResetSuffix.physical_accepting_paths
#print axioms Direct196Overflow.AZeroZeroResetSuffix.reverse_nine_ports
#print axioms Direct196Overflow.AZeroZeroResetSuffix.reverse_nine_room
#print axioms Direct196Overflow.AZeroZeroResetSuffix.reverse_first_non_nine
#print axioms Direct196Overflow.AZeroZeroResetSuffix.nineBalance
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_nine_block
#print axioms Direct196Overflow.AZeroZeroResetSuffix.ZeroBlock
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_zero_block
#print axioms Direct196Overflow.AZeroZeroResetSuffix.NineBlock
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_reset_inlet
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_inlet_blocks
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_high_tail_inputs
#print axioms Direct196Overflow.AZeroZeroResetSuffix.SelectedResetHistory
#print axioms Direct196Overflow.AZeroZeroResetSuffix.SuffixOutcome
#print axioms Direct196Overflow.AZeroZeroResetSuffix.ActualResetSuffixData
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_selected_reset_suffix
#print axioms Direct196Overflow.AZeroZeroResetSuffix.actual_first_hit_reset_suffix
