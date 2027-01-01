import P196.Direct196Overflow.AZeroTwelveFiveTransfer

/-!
The initial zero continuation is physically center-compatible, but its
whole selected G row would produce an earlier palindrome. The original
first-hit hypothesis therefore forces the SAME initial zero witness to
exit before the center. This does not remove later zero-return controls:
their preceding G coefficients need not all be at most nine.
All source remains uncompiled.
-/
namespace Direct196Overflow.AZeroInitialZeroFirstHit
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
open Direct196Overflow.AZeroTwelveFiveTransfer
set_option autoImplicit false
set_option Elab.async false

private theorem initial_prefix_small (q : Nat → Nat) (m i : Nat)
    (hp : wordPrefix q (m+3)=[7,7] ++ List.replicate (m+1) 0)
    (hi : i<m+3) : q i≤9 := by
  have hv := ZeroGapBWhole.prefix_value q (m+3)
    ([7,7] ++ List.replicate (m+1) 0) hp i hi
  rw [hv]
  cases i with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ j =>
      change (List.replicate (m+1) 0).getD j 0≤9
      simp

/-- The full original G prefix, SAME zero run, and genuine central carry
give a small coefficient at every physical column. Even and odd widths
are treated separately; no new center value is assumed. -/
theorem actual_initial_zero_terminal_palindrome
    (t N m : Nat) (f g h : Nat → Nat)
    (history : SelectedResetHistory t N m f g h)
    (room : 2*(m+6)≤N)
    (inletZero : columnSum g N (m+5)=0)
    (run : ∀ i, m+6≤i → i<N/2 → columnSum g N i=0)
    (center : Ports (actualState N (columnSum g N) (N/2)) 0 0 0) :
    (∀ i, i<N → columnSum g N i≤9) ∧
    Palindrome (step (orbit 196 (t-3))) := by
  obtain ⟨hg,hcg,hpg,hh,hch,hph,hgf,hhg,gSeven,gNextSeven,
    gLow,gNextLow,gInnerLow,gHigh,gNextHigh,gInnerHigh,hNine,hLow⟩ := history
  let q := columnSum g N
  have left : ∀ i, i<N/2 → q i≤9 := by
    intro i hi
    by_cases prefix : i<m+3
    · exact initial_prefix_small q m i hpg prefix
    · by_cases first : i=m+3
      · simpa only [q,first,gSeven] using (by decide : 7≤9)
      · by_cases second : i=m+4
        · simpa only [q,second,gNextSeven] using (by decide : 7≤9)
        · by_cases inlet : i=m+5
          · simpa only [q,inlet,inletZero] using (by decide : 0≤9)
          · have hz := run i (by omega) hi
            change columnSum g N i≤9
            omega
  have centerSmall : q (N/2)≤9 := by
    by_cases even : N%2=0
    · have mirror : N-1-N/2<N/2 := by omega
      have symmetric : q (N/2)=q (N-1-N/2) :=
        columnSum_symmetric g N (N/2) (by omega)
      rw [symmetric]
      exact left _ mirror
    · have reflected : N-N/2=N/2+1 := by omega
      have low : carry q (N/2)=0 := center.2.1
      have high : carry q (N-N/2)=0 := center.2.2
      rw [reflected] at high
      have quotient : (q (N/2)+carry q (N/2))/10=0 := by
        simpa only [carry] using high
      omega
  have full : ∀ i, i<N → q i≤9 := by
    intro i hi
    by_cases lower : i<N/2
    · exact left i lower
    · by_cases middle : i=N/2
      · simpa only [middle] using centerSmall
      · have mirror : N-1-i<N/2 := by omega
        have symmetric : q i=q (N-1-i) := columnSum_symmetric g N i hi
        rw [symmetric]
        exact left _ mirror
  have pal := (step_palindrome_iff_no_overflow g N
    hg.1 hg.2.1 hg.2.2.1 hcg).mpr full
  rw [hg.2.2.2] at pal
  exact ⟨full,pal⟩

/-- The original first-hit guard excludes equality at the SAME supplied
zero-block witness. Every run field is retained by the caller. -/
theorem actual_initial_zero_witness_strict
    (t N m k : Nat) (d e f g h : Nat → Nat)
    (ht : 3≤t)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (history : SelectedResetHistory t N m f g h)
    (outcome : SuffixOutcome N (m+5)
      (columnSum h (N-1)) (columnSum g N)
      (columnSum f N) (columnSum e (N+1)) (columnSum d (N+1)))
    (inletZero : columnSum g N (m+5)=0)
    (lower : m+6≤k) (upper : k≤N/2)
    (run : ∀ i, m+6≤i → i<k →
      columnSum g N i=0 ∧ columnSum f N i=0 ∧
      columnSum e (N+1) i=0 ∧ columnSum d (N+1) i=0 ∧
      ZeroTail (actualState N (columnSum g N) i)
        (actualState N (columnSum f N) i)
        (actualState (N+1) (columnSum e (N+1)) i) ∧
      Balance (actualState (N-1) (columnSum h (N-1)) i) 0)
    (tail : ZeroTail (actualState N (columnSum g N) k)
      (actualState N (columnSum f N) k)
      (actualState (N+1) (columnSum e (N+1)) k)) :
    k<N/2 := by
  by_contra notStrict
  have same : k=N/2 := by omega
  have zeros : ∀ i, m+6≤i → i<N/2 → columnSum g N i=0 := by
    intro i hi inside
    exact (run i hi (by omega)).1
  have center : Ports (actualState N (columnSum g N) (N/2)) 0 0 0 := by
    simpa only [same] using tail.1
  have smallPal := actual_initial_zero_terminal_palindrome
    t N m f g h history (by have room := outcome.2.1; omega)
    inletZero zeros center
  have index : t-3+1=t-2 := by omega
  have early : Palindrome (orbit 196 (t-2)) := by
    rw [← index]
    exact smallPal.2
  exact (hfirst (t-2) (by omega)) early

/-- Whole old zero-block first, then the SAME witness with its genuine
seven return and all three center/interior alternatives preserved. -/
def InitialZeroProgressAt (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  CenteredZeroBlock N start h g f e d ∧
  ∃ k, start≤k ∧ k<N/2 ∧
    (∀ i, start≤i → i<k →
      g i=0 ∧ f i=0 ∧ e i=0 ∧ d i=0 ∧
      ZeroTail (actualState N g i) (actualState N f i) (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) 0) ∧
    ZeroTail (actualState N g k) (actualState N f k) (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 0 ∧
    SevenReturnAt N k h g f e d ∧ SevenControl N k h g f e d

theorem actual_initial_zero_block_progress
    (t N m : Nat) (d e f g h : Nat → Nat)
    (ht : 3≤t)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (history : SelectedResetHistory t N m f g h)
    (outcome : SuffixOutcome N (m+5)
      (columnSum h (N-1)) (columnSum g N)
      (columnSum f N) (columnSum e (N+1)) (columnSum d (N+1)))
    (inletZero : columnSum g N (m+5)=0)
    (known : CenteredZeroBlock N (m+6)
      (columnSum h (N-1)) (columnSum g N)
      (columnSum f N) (columnSum e (N+1)) (columnSum d (N+1))) :
    InitialZeroProgressAt N (m+6)
      (columnSum h (N-1)) (columnSum g N)
      (columnSum f N) (columnSum e (N+1)) (columnSum d (N+1)) := by
  refine ⟨known,?_⟩
  obtain ⟨k,lower,upper,run,tail,balance,stop⟩ := known
  have strict := actual_initial_zero_witness_strict
    t N m k d e f g h ht hfirst history outcome inletZero lower upper run tail
  rcases stop with terminal | returned
  · omega
  · exact ⟨k,lower,strict,run,tail,balance,returned.1,returned.2⟩

/-- Original endpoint first. The chosen G/H witnesses are reused; the
entire nine arm remains literal. Later zero returns are not excluded. -/
def FirstHitOneResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  OneResetData t L m d e f ∧
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    ((carry (columnSum f (L-1)) ((L-1)-(m+5))=0 ∧
      columnSum g (L-1) (m+5)=0 ∧ columnSum f (L-1) (m+5)=0 ∧
      InitialZeroProgressAt (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)) ∨
     (carry (columnSum f (L-1)) ((L-1)-(m+5))=1 ∧
      columnSum g (L-1) (m+5)=4 ∧ columnSum f (L-1) (m+5)=9 ∧
      OneControlledBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L)))

theorem actual_supplied_first_hit_one_data
    (t L m : Nat) (d e f : Nat → Nat)
    (ht : 3≤t)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (given : OneResetData t L m d e f) :
    FirstHitOneResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨old,g,h,history,outcome,arms⟩ := given
  have hL : 0<L := by have room := outcome.2.1; omega
  have width : (L-1)+1=L := by omega
  refine ⟨g,h,history,outcome,?_⟩
  rcases arms with zero | nine
  · left
    refine ⟨zero.1,zero.2.1,zero.2.2.1,?_⟩
    have result := actual_initial_zero_block_progress
      t (L-1) m d e f g h ht hfirst history
      (by simpa only [width] using outcome) zero.2.1
      (by simpa only [width] using zero.2.2.2)
    simpa only [width] using result
  · exact Or.inr nine

/-- The original seven inputs and complete earlier conclusion are retained.
The only new contradiction uses first-hit minimality at the actual time t-2. -/
theorem actual_first_hit_initial_zero_progress
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      TwelveResetData t L m d e f → OneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      OneResetData t L m d e f → FirstHitOneResetData t L m d e f) := by
  have old := actual_first_hit_one_low t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  have late := FirstHitClock105.palindrome_successor_late t hpal
  exact actual_supplied_first_hit_one_data t L m d e f (by omega) hfirst given

end Direct196Overflow.AZeroInitialZeroFirstHit
