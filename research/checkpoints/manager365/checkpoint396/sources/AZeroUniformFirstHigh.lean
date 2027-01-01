import P196.Direct196Overflow.AZeroInitialZeroFirstHit

/-!
Uniform first-high progress through the SAME actual low reset corridor.
The first-hit hypothesis rules out a wholly small G row. Existing zero
blocks and seven returns therefore reach a supplied nine block, whose
first high coefficient is fourteen. The induction moves only within
the fixed row; it does not exclude the later HighTail control or prove
the original A branch impossible.
The private prefix helper below is literal from AZeroInitialZeroFirstHit.
All source remains uncompiled.
-/
namespace Direct196Overflow.AZeroUniformFirstHigh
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
open Direct196Overflow.AZeroInitialZeroFirstHit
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

private theorem full_small_of_left (N : Nat) (q : Nat → Nat)
    (ad : Admissible N q)
    (left : ∀ i, i<N/2 → q i≤9)
    (center : q (N/2)≤9) :
    ∀ i, i<N → q i≤9 := by
  intro i hi
  by_cases lower : i<N/2
  · exact left i lower
  · by_cases middle : i=N/2
    · simpa only [middle] using center
    · have mirror : N-1-i<N/2 := by omega
      rw [ad.2.2.2.1 i hi]
      exact left _ mirror

private theorem full_small_of_zero_center (N : Nat) (q : Nat → Nat)
    (ad : Admissible N q)
    (left : ∀ i, i<N/2 → q i≤9)
    (center : Ports (actualState N q (N/2)) 0 0 0) :
    ∀ i, i<N → q i≤9 := by
  apply full_small_of_left N q ad left
  by_cases even : N%2=0
  · have positive := ad.1
    have room : N/2<N := by omega
    have mirror : N-1-N/2<N/2 := by omega
    rw [ad.2.2.2.1 (N/2) room]
    exact left _ mirror
  · have reflected : N-N/2=N/2+1 := by omega
    have low : carry q (N/2)=0 := center.2.1
    have high : carry q (N-N/2)=0 := center.2.2
    rw [reflected] at high
    have quotient : (q (N/2)+carry q (N/2))/10=0 := by
      simpa only [carry] using high
    omega

/-- First-hit minimality forbids a wholly small SAME G row at t-3.
The contradiction is the actual palindrome at t-2, not ending carry zero
by itself. -/
theorem actual_selected_g_not_small
    (t N m : Nat) (f g h : Nat → Nat)
    (ht : 3≤t)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (history : SelectedResetHistory t N m f g h) :
    ¬ (∀ i, i<N → columnSum g N i≤9) := by
  intro small
  have canonical := history.1
  have ending := history.2.1
  have pal := (step_palindrome_iff_no_overflow g N
    canonical.1 canonical.2.1 canonical.2.2.1 ending).mpr small
  rw [canonical.2.2.2] at pal
  have same : t-3+1=t-2 := by omega
  have early : Palindrome (orbit 196 (t-2)) := by
    rw [← same]
    exact pal
  exact (hfirst (t-2) (by omega)) early

/-- Full first-high certificate. The last nine-run start b and exit k
refer to the SAME physical row. Every earlier G coefficient is small;
all actual nine-run cuts and the complete existing high successor stay. -/
def FirstHighAt (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  ∃ b k, start≤b ∧ b≤k ∧ 2*k<N ∧ (k-b)%2=1 ∧
    (∀ i, i<k → g i≤9) ∧
    (∀ i, b≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-b))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧
    HighSuccessor N (k+1) h g f e d

private theorem first_high_weaken_start
    (N start next : Nat) (h g f e d : Nat → Nat)
    (earlier : start≤next) (given : FirstHighAt N next h g f e d) :
    FirstHighAt N start h g f e d := by
  obtain ⟨b,k,nb,bk,room,odd,prefix,run,g14,f9,e0,d0,high,balance,control⟩ := given
  exact ⟨b,k,by omega,bk,room,odd,prefix,run,g14,f9,e0,d0,high,balance,control⟩

/-- Consume the supplied selected nine-run witness; no later exit is
selected independently of that record. -/
theorem actual_supplied_nine_first_high
    (N start : Nat) (h g f e d : Nat → Nat)
    (prefix : ∀ i, i<start → g i≤9)
    (given : ControlledNineBlock N start h g f e d) :
    ControlledNineBlock N start h g f e d ∧
    FirstHighAt N start h g f e d := by
  refine ⟨given,?_⟩
  obtain ⟨k,sk,room,odd,run,g14,f9,e0,d0,high,balance,control⟩ := given
  refine ⟨start,k,Nat.le_refl _,sk,room,odd,?_,run,
    g14,f9,e0,d0,high,balance,control⟩
  intro i ik
  by_cases before : i<start
  · exact prefix i before
  · have value := (run i (by omega) ik).1
    omega

private theorem prefix_after_seven
    (k : Nat) (g : Nat → Nat)
    (prefix : ∀ i, i<k → g i≤9)
    (first : g k=7) (second : g (k+1)=7) (inlet : g (k+2)≤9) :
    ∀ i, i<k+3 → g i≤9 := by
  intro i hi
  by_cases before : i<k
  · exact prefix i before
  · by_cases same : i=k
    · simpa only [same,first] using (by decide : 7≤9)
    · by_cases next : i=k+1
      · simpa only [next,second] using (by decide : 7≤9)
      · have last : i=k+2 := by omega
        simpa only [last] using inlet

/-- Uniform low-corridor transfer. Each recursive zero continuation is
the one already retained by SevenControl at k+3, with measure N/2-start.
Only center stops preceded entirely by small G coefficients are removed.
No post-high zero return is discarded. -/
theorem actual_zero_corridor_first_high
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (size : 3≤N)
    (notSmall : ¬ (∀ i, i<N → g i≤9))
    (prefix : ∀ i, i<start → g i≤9)
    (given : CenteredZeroBlock N start h g f e d) :
    CenteredZeroBlock N start h g f e d ∧
    FirstHighAt N start h g f e d := by
  have aux : ∀ fuel start, N/2-start=fuel →
      (∀ i, i<start → g i≤9) →
      CenteredZeroBlock N start h g f e d →
      FirstHighAt N start h g f e d := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro start distance prefix known
      obtain ⟨k,lower,upper,run,tail,balance,stop⟩ := known
      have prior : ∀ i, i<k → g i≤9 := by
        intro i ik
        by_cases before : i<start
        · exact prefix i before
        · have zero := (run i (by omega) ik).1
          omega
      rcases stop with terminal | returned
      · have left : ∀ i, i<N/2 → g i≤9 := by
          intro i hi
          exact prior i (by omega)
        have center : Ports (actualState N g (N/2)) 0 0 0 := by
          simpa only [terminal] using tail.1
        exact False.elim (notSmall
          (full_small_of_zero_center N g rows.gAd left center))
      · obtain ⟨back,control⟩ := returned
        obtain ⟨strict,_zero,_balance,gSeven,_f14,_e5,_d11,_seven,
          _b7,gNextSeven,_f14next,_e10,_d0,_fHigh,inlet,nextBalance⟩ := back
        rcases control.2 with interior | center
        · obtain ⟨room,continuation⟩ := interior
          rcases continuation.2.2 with zero | nine
          · have nextPrefix := prefix_after_seven k g prior gSeven gNextSeven
              (by have value := zero.2.1; omega)
            have resolved := (actual_zero_block_resolved N (k+3)
              h g f e d rows size zero.2.2.2).2
            have centered := (actual_centered_zero_block N (k+3)
              h g f e d rows size resolved).2
            have decrease : N/2-(k+3)<fuel := by omega
            have next := ih (N/2-(k+3)) decrease (k+3) rfl nextPrefix centered
            exact first_high_weaken_start N start (k+3) h g f e d (by omega) next
          · have nextPrefix := prefix_after_seven k g prior gSeven gNextSeven
              (by have value := nine.2.1; omega)
            have controlled := (actual_controlled_nine_block N (k+3)
              h g f e d rows size nine.2.2.2).2
            have next := (actual_supplied_nine_first_high N (k+3)
              h g f e d nextPrefix controlled).2
            exact first_high_weaken_start N start (k+3) h g f e d (by omega) next
        · rcases center.2 with even | odd
          · have width := even.1
            have half : N/2=k+1 := by omega
            have left : ∀ i, i<N/2 → g i≤9 := by
              intro i hi
              by_cases before : i<k
              · exact prior i before
              · have same : i=k := by omega
                simpa only [same,gSeven] using (by decide : 7≤9)
            have middle : g (N/2)≤9 := by
              simpa only [half,gNextSeven] using (by decide : 7≤9)
            exact False.elim (notSmall (full_small_of_left N g rows.gAd left middle))
          · have width := odd.1
            have centerZero := odd.2.1
            have half : N/2=k+2 := by omega
            have left : ∀ i, i<N/2 → g i≤9 := by
              intro i hi
              by_cases before : i<k
              · exact prior i before
              · by_cases same : i=k
                · simpa only [same,gSeven] using (by decide : 7≤9)
                · have next : i=k+1 := by omega
                  simpa only [next,gNextSeven] using (by decide : 7≤9)
            have middle : g (N/2)≤9 := by
              simpa only [half,centerZero] using (by decide : 0≤9)
            exact False.elim (notSmall (full_small_of_left N g rows.gAd left middle))
  exact ⟨given,aux (N/2-start) start rfl prefix given⟩


/-- Whole supplied first-hit endpoint first. The SAME selected G/H rows
are retained together with the actual first-high certificate. -/
def FirstHighResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  FirstHitOneResetData t L m d e f ∧
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    FirstHighAt (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)

/-- Reuse the original G/H witnesses once. On the zero arm, the explicit
strict witness from InitialZeroProgressAt supplies the starting block.
On the nine arm, the original OneControlledBlock witness is retained. -/
theorem actual_supplied_first_high_data
    (t L m : Nat) (d e f : Nat → Nat)
    (ht : 3≤t)
    (hfirst : ∀ u, u≤t → ¬Palindrome (orbit 196 u))
    (given : FirstHitOneResetData t L m d e f) :
    FirstHighResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨_old,g,h,history,outcome,arms⟩ := given
  refine ⟨g,h,history,outcome,?_⟩
  have notSmall := actual_selected_g_not_small t (L-1) m f g h ht hfirst history
  have rows := outcome.1
  have size : 3≤L-1 := by have room := outcome.2.1; omega
  obtain ⟨_hg,_hcg,hpg,_hh,_hch,_hph,_hgf,_hhg,gSeven,gNextSeven,
    _gLow,_gNextLow,_gInnerLow,_gHigh,_gNextHigh,_gInnerHigh,_hNine,_hLow⟩ := history
  have beforeInlet : ∀ i, i<m+5 → columnSum g (L-1) i≤9 := by
    intro i hi
    by_cases prefix : i<m+3
    · exact initial_prefix_small (columnSum g (L-1)) m i hpg prefix
    · by_cases first : i=m+3
      · simpa only [first,gSeven] using (by decide : 7≤9)
      · have second : i=m+4 := by omega
        simpa only [second,gNextSeven] using (by decide : 7≤9)
  rcases arms with zero | nine
  · have prefix : ∀ i, i<m+6 → columnSum g (L-1) i≤9 := by
      intro i hi
      by_cases before : i<m+5
      · exact beforeInlet i before
      · have same : i=m+5 := by omega
        have value := zero.2.1
        simpa only [same,value] using (by decide : 0≤9)
    have progress := zero.2.2.2
    obtain ⟨k,lower,strict,run,tail,balance,returned,control⟩ := progress.2
    have supplied : CenteredZeroBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) :=
      ⟨k,lower,by omega,run,tail,balance,Or.inr ⟨returned,control⟩⟩
    exact (actual_zero_corridor_first_high (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)
      rows size notSmall prefix supplied).2
  · have prefix : ∀ i, i<m+6 → columnSum g (L-1) i≤9 := by
      intro i hi
      by_cases before : i<m+5
      · exact beforeInlet i before
      · have same : i=m+5 := by omega
        have value := nine.2.1
        simpa only [same,value] using (by decide : 4≤9)
    obtain ⟨_twelve,k,lower,room,odd,run,g14,f9,e0,d0,high,balance,one⟩ :=
      nine.2.2.2
    have controlled : ControlledNineBlock (L-1) (m+6)
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) :=
      ⟨k,lower,room,odd,run,g14,f9,e0,d0,high,balance,one.1.1.1.1.1⟩
    exact (actual_supplied_nine_first_high (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)
      prefix controlled).2

/-- The literal original seven inputs and complete earlier endpoint are
retained. Every first-high and center premise is supplied internally. -/
theorem actual_first_hit_uniform_first_high
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ((((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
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
      OneResetData t L m d e f → FirstHitOneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHitOneResetData t L m d e f → FirstHighResetData t L m d e f) := by
  have old := actual_first_hit_initial_zero_progress t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  have late := FirstHitClock105.palindrome_successor_late t hpal
  exact actual_supplied_first_high_data t L m d e f (by omega) hfirst given

end Direct196Overflow.AZeroUniformFirstHigh
