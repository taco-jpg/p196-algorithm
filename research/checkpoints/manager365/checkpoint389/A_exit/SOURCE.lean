import P196.Direct196Overflow.AZeroZeroResetSuffix

/-!
Consume the two nonzero exits of the SAME actual zero-reset block.
The G2 exit is incompatible with an original physical high trap.
The G7 exit returns to the SAME inlet one physical column later.
This does not remove the terminal-zero or HighTail14/16 alternatives.
-/
namespace Direct196Overflow.AZeroZeroResetExitConsumers
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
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

/-- The coefficient9 case is retained explicitly: it gives the actual
F/E high trap at the successor, rather than an off-nine quotient shortcut. -/
theorem two_exit_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (hin : TwoExit g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b)
    (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d)
    (bin : d=0 ∨ d=11) :
    (a=12 ∧ b=5 ∧ c=10 ∧ d=0 ∧ g'.high=1) ∨
    (a=17 ∧ b=14 ∧ c=10 ∧ d=0) ∨
    (a=14 ∧ b=9 ∧ c=15 ∧ d=11) ∨
    (a=9 ∧ b=9 ∧ c=15 ∧ d=11 ∧ AZeroAbsorbingHigh.HighTrapped f' e') := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := hin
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
  have fe : b%10+(5+f.high)=c := by
    simpa only [emit,fo,Nat.one_ne_zero,if_false,fl,fd,Nat.add_zero] using fm
  have ee : c%10+(c+e'.high)%10=d := by
    simpa only [emit,eo,if_pos rfl,el,Nat.add_zero] using em
  have cases :
      (a=12 ∧ b=5 ∧ c=10 ∧ d=0 ∧ g'.high=1) ∨
      (a=17 ∧ b=14 ∧ c=10 ∧ d=0) ∨
      (a=14 ∧ b=9 ∧ c=15 ∧ d=11) ∨
      (a=9 ∧ b=9 ∧ c=15 ∧ d=11 ∧ f'.high=1 ∧ e'.high=1) := by
    rcases bin with zero | eleven <;> omega
  rcases cases with twelve | seventeen | fourteen | nine
  · exact Or.inl twelve
  · exact Or.inr (Or.inl seventeen)
  · exact Or.inr (Or.inr (Or.inl fourteen))
  · obtain ⟨no,nl⟩ := next_fields f f' b ft
    have nd := growing_delay f f' b ft fo
    refine Or.inr (Or.inr (Or.inr ⟨nine.1,nine.2.1,nine.2.2.1,
      nine.2.2.2.1,?_,?_,?_,?_,?_⟩))
    all_goals omega

/-- An actual G2 exit cannot occur on the supplied physical rows.
Both physical trap applications derive their center room internally. -/
theorem actual_two_exit_impossible
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (room : 2*i≤N) (hb : Balance (actualState (N-1) h i) 2) :
    ¬ TwoExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) := by
  intro two
  have strict : 2*i<N := by
    by_cases hs : 2*i<N
    · exact hs
    · have meet : (actualState N g i).low=(actualState N g i).high := by
        change carry g i=carry g (N-i)
        congr 1
        omega
      have lo := two.1.2.1
      have hi := two.1.2.2
      omega
  have domain : i<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows domain
  have branches := two_exit_step _ _ _ _ _ _ _ _ _ _ two
    gt ft et gm fm em (rows.binary i (by omega))
  have hEmit : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=g i := by
    simpa only [emit,hb.1,Nat.one_ne_zero,if_false] using hm
  have hrem := Nat.mod_lt (h i+(actualState (N-1) h i).low) (by decide : 0<10)
  have upper : g i≤12 := by
    have bit := hb.2.2.1
    have balance := hb.2.2.2
    omega
  rcases branches with twelve | seventeen | fourteen | nine
  · obtain ⟨hNine,hLo,hHi,trap⟩ := maximum_output_high_trap
      _ _ _ (h i) 2 ht hb (by simpa only [Nat.reduceAdd] using hm.trans twelve.1)
      twelve.2.2.2.2
    have hroom : 2*i<N-1 := by
      have weak : 2*i≤N-1 := by omega
      by_cases hs : 2*i<N-1
      · exact hs
      · have meet : (actualState (N-1) h i).low=
            (actualState (N-1) h i).high := by
          change carry h i=carry h ((N-1)-i)
          congr 1
          omega
        omega
    have nextRoom := reverse_nine_room h (N-1) i rows.hAd hroom hLo hHi hNine
    exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
      h g (N-1) N (i+1) rows.hAd rows.gAd (by omega) (by omega)
      (fun k hk => rows.hMap k (by omega))) trap
  · omega
  · omega
  · have nextRoom := reverse_nine_room g N i rows.gAd strict
      two.1.2.1 two.1.2.2 nine.1
    exact (AZeroActualDualTrap.physical_successor_avoids_high_trap
      f e N (N+1) (i+1) rows.fAd rows.eAd (by omega) (by omega)
      (fun k hk => rows.fMap k (by omega))) nine.2.2.2.2

/-- The other zero-block exit keeps its actual reflected F bit.
Its smaller projected G2 alternative is not dropped in this scalar step. -/
theorem seven_exit_step
    (g f e g' f' e' : State) (a b c d : Nat)
    (hin : SevenExit g f e)
    (gt : Transition g a g') (ft : Transition f b f')
    (et : Transition e c e')
    (gm : emit g a g'.high=b)
    (fm : emit f b f'.high=c)
    (em : emit e c e'.high=d)
    (bin : d=0 ∨ d=11) :
    (a=2 ∧ b=5 ∧ c=10 ∧ d=0 ∧ f.high=0) ∨
    (a=7 ∧ b=14 ∧ c=10 ∧ d=0 ∧ f.high=1 ∧ Inlet g' f' e') := by
  obtain ⟨⟨go,gl,gh⟩,fo,fl,fh,fd,⟨eo,el,eh⟩⟩ := hin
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
  have cases :
      (a=2 ∧ b=5 ∧ c=10 ∧ d=0 ∧ f.high=0) ∨
      (a=7 ∧ b=14 ∧ c=10 ∧ d=0 ∧ f.high=1 ∧ g'.high=0 ∧ e'.high=0) := by
    rcases bin with zero | eleven <;> omega
  rcases cases with small | seven
  · exact Or.inl small
  · obtain ⟨ng,nl⟩ := next_fields g g' a gt
    obtain ⟨nf,fl'⟩ := next_fields f f' b ft
    obtain ⟨ne,el'⟩ := next_fields e e' c et
    have nd := growing_delay f f' b ft fo
    right
    refine ⟨seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,seven.2.2.2.2.1,
      ⟨?_,?_,?_⟩,?_,?_,fb,?_,⟨?_,?_,?_⟩⟩
    all_goals omega

/-- The SAME actual SevenExit returns to Inlet with balance0 at i+1.
No traversal is selected; the index is the original physical successor. -/
theorem actual_seven_exit_returns
    (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hi : i<N-1)
    (hs : SevenExit (actualState N g i) (actualState N f i)
      (actualState (N+1) e i))
    (hb : Balance (actualState (N-1) h i) 7) :
    g i=7 ∧ f i=14 ∧ e i=10 ∧ d i=0 ∧ carry f (N-i)=1 ∧
    Inlet (actualState N g (i+1)) (actualState N f (i+1))
      (actualState (N+1) e (i+1)) ∧
    Balance (actualState (N-1) h (i+1)) 0 := by
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ := physical_steps N i h g f e d rows hi
  have cases := seven_exit_step _ _ _ _ _ _ _ _ _ _ hs
    gt ft et gm fm em (rows.binary i (by omega))
  have hEmit : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=g i := by
    simpa only [emit,hb.1,Nat.one_ne_zero,if_false] using hm
  have lower : 6≤g i := by
    have low := hb.2.1
    have bal := hb.2.2.2
    omega
  rcases cases with small | seven
  · omega
  · have next := balance_step _ _ (h i) 7 7 ht hb (hm.trans seven.1)
      (by decide) (by decide)
    exact ⟨seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,
      seven.2.2.2.2.1,seven.2.2.2.2.2,by simpa only [Nat.sub_self] using next⟩


/-- The same supplied zero block with its G2 alternative removed. A G7
exit returns at k+2 as a full-column statement; that index is not silently
assumed to satisfy the earlier folded-inlet room bound. -/
def ResolvedZeroBlock (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ k, start≤k ∧ k≤N/2 ∧
    (∀ i, start≤i → i<k →
      g i=0 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      ZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) 0) ∧
    ZeroTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 0 ∧
    (k=N/2 ∨ (k<N/2 ∧
      g k=7 ∧ f k=14 ∧ e k=5 ∧ d k=11 ∧
      SevenExit (actualState N g (k+1)) (actualState N f (k+1))
        (actualState (N+1) e (k+1)) ∧
      Balance (actualState (N-1) h (k+1)) 7 ∧
      g (k+1)=7 ∧ f (k+1)=14 ∧ e (k+1)=10 ∧ d (k+1)=0 ∧
      carry f (N-(k+1))=1 ∧
      Inlet (actualState N g (k+2)) (actualState N f (k+2))
        (actualState (N+1) e (k+2)) ∧
      Balance (actualState (N-1) h (k+2)) 0))

/-- Consume the supplied block's existing witness. No new traversal or
minimum occurrence is selected. The tiny width bound follows internally
from every original selected suffix's m+5 inlet room. -/
theorem actual_zero_block_resolved
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hN : 3≤N)
    (given : ZeroBlock N start h g f e d) :
    ZeroBlock N start h g f e d ∧ ResolvedZeroBlock N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,sk,kr,prefix,zero,bal,ending⟩ := given
  refine ⟨k,sk,kr,prefix,zero,bal,?_⟩
  rcases ending with center | exits
  · exact Or.inl center
  · obtain ⟨strict,twoOrSeven⟩ := exits
    rcases twoOrSeven with two | seven
    · exact False.elim ((actual_two_exit_impossible N (k+1) h g f e d rows
        (by omega) two.2.2.2.2.2) two.2.2.2.2.1)
    · have domain : k+1<N-1 := by omega
      have back := actual_seven_exit_returns N (k+1) h g f e d rows domain
        seven.2.2.2.2.1 seven.2.2.2.2.2
      have joined : Inlet (actualState N g (k+2)) (actualState N f (k+2))
          (actualState (N+1) e (k+2)) ∧
          Balance (actualState (N-1) h (k+2)) 0 := by
        simpa only [show k+1+1=k+2 by omega] using back.2.2.2.2.2
      exact Or.inr ⟨strict,seven.1,seven.2.1,seven.2.2.1,seven.2.2.2.1,
        seven.2.2.2.2.1,seven.2.2.2.2.2,
        back.1,back.2.1,back.2.2.1,back.2.2.2.1,back.2.2.2.2.1,
        joined.1,joined.2⟩

def ResolvedResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    ((carry (columnSum f (L-1)) ((L-1)-(m+5))=0 ∧
      columnSum g (L-1) (m+5)=0 ∧ columnSum f (L-1) (m+5)=0 ∧
      ResolvedZeroBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)) ∨
     (carry (columnSum f (L-1)) ((L-1)-(m+5))=1 ∧
      columnSum g (L-1) (m+5)=4 ∧ columnSum f (L-1) (m+5)=9 ∧
      NineBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)))

/-- Retain the complete supplied actual datum and its SAME G/H witnesses. -/
theorem actual_supplied_reset_resolution
    (t L m : Nat) (d e f : Nat → Nat)
    (given : ActualResetSuffixData t L m d e f) :
    ActualResetSuffixData t L m d e f ∧ ResolvedResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨g,h,history,outcome⟩ := given
  refine ⟨g,h,history,outcome,?_⟩
  obtain ⟨rows,room,_ha,_ga,_fa,_ea,_inlet,_bal,_e5,_d11,arms,_high⟩ := outcome
  rcases arms with zero | nine
  · have resolved := (actual_zero_block_resolved (L-1) (m+5+1)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)
      rows (by omega) zero.2.2.2).2
    left
    refine ⟨zero.1,zero.2.1,zero.2.2.1,?_⟩
    simpa only [show m+5+1=m+6 by omega] using resolved
  · right
    simpa only [show m+5+1=m+6 by omega] using nine

/-- The original seven-input endpoint, with the entire70e140 result first.
Only the actual G2 continuation is removed. Original center alternatives,
the G7 full-column return, and HighTail14/16 remain explicit. -/
theorem actual_first_hit_reset_exit_refinement
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      ActualResetSuffixData t L m d e f → ResolvedResetData t L m d e f) := by
  have old := actual_first_hit_reset_suffix t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact (actual_supplied_reset_resolution t L m d e f given).2

end Direct196Overflow.AZeroZeroResetExitConsumers
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.two_exit_step
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.actual_two_exit_impossible
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.seven_exit_step
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.actual_seven_exit_returns

#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.ResolvedZeroBlock
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.actual_zero_block_resolved
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.ResolvedResetData
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.actual_supplied_reset_resolution
#print axioms Direct196Overflow.AZeroZeroResetExitConsumers.actual_first_hit_reset_exit_refinement
