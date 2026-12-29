import P196.NeutralNineCap.EightBulkOuterMarginCompatibility

/-! Construct the next observed E8 candidate from the original
physical carry ports and exact outer-margin compatibility. The accepted
collar-location theorem supplies its room condition; no target candidate
or target observation is assumed. Persistence of the physical boundary
conditions and actual196 entry remain separate obligations. -/
namespace NeutralNineCap.EightBulkWidthTrackingCandidate

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkGapCollarCandidates
open NeutralNineCap.EightBulkObservedPhysicalTransition
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkOriginalPortContinuation
open NeutralNineCap.EightBulkOuterMarginCompatibility

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Both next margin widths and the next literal candidate are derived.
The candidate advances by the original zero/one crop, while the gap grows
by the actual global overflow. The original finite physical edge and
prefix Step refer to that same candidate and same successor row. -/
theorem original_boundaries_force_width_tracking_candidate
    (L : Nat) (q : Nat→Nat)
    (a m n x y : Nat) (gap : List Nat)
    (t : Fin 304) (c : Fin (gap.length+1))
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hsource : IsCandidate x y gap t.val c)
    (hlow : carry q (a-1+c.val)=lowIn t.val)
    (hhigh : carry q (L-(a-1+c.val+8))=highIn t.val)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length)
    (hwrap : (rightFrameAt t.val).targetLeft.length=1 →
      nextColumns q L (a-1+c.val+8)=vPrev t.val)
    (hdelay : (rightFrameAt t.val).targetLeft.length=0 → carry q L=1 →
      extended q L (L-(a-1+c.val))=highA t.val)
    (hflat : carry q L=0 →
      carry q (a-m)=x/10 ∧ carry q (L-a)=x/10 ∧
      carry q (a+gap.length)=y/10 ∧
      carry q (L-(a+gap.length+n))=y/10)
    (hgrowth : carry q L=1 →
      0<a-m ∧ a+gap.length+n<L ∧
      (q (a-m-1)=x ∨ q (a-m-1)=27-2*x) ∧
      (q (a+gap.length+n)=y ∨ q (a+gap.length+n)=27-2*y)) :
    let g := carry q L
    let G := widthTrackingGap x y gap g
    G.length=gap.length+g ∧
    a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y) ∧
    ∃ c' : Fin (G.length+1),
      c'.val=c.val+(rightFrameAt t.val).targetLeft.length ∧
      IsCandidate (18-x) (18-y) G (t.val+1) c' ∧
      CandidatePhysicalEdge t x y gap c (18-x) (18-y) G c' g ∧
      Step t (candidateTail x y gap c)
        (candidateTail (18-x) (18-y) G c')
        (observedHigh x y gap (c.val+15)) := by
  let g := carry q L
  let G := widthTrackingGap x y gap g
  change G.length=gap.length+g ∧
    a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y) ∧
    ∃ c' : Fin (G.length+1),
      c'.val=c.val+(rightFrameAt t.val).targetLeft.length ∧
      IsCandidate (18-x) (18-y) G (t.val+1) c' ∧
      CandidatePhysicalEdge t x y gap c (18-x) (18-y) G c' g ∧
      Step t (candidateTail x y gap c)
        (candidateTail (18-x) (18-y) G c')
        (observedHigh x y gap (c.val+15))
  have hs : c.val+6≤gap.length := hsource.1
  have hcrop : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using (existingPhysicalObservedSchedule t).2.2.2
  have hsrc : ∀ i,i<8→
      q (a-1+c.val+i)=(word t.val).getD i 0 := by
    intro i hi
    have he := existingPhysicalObservedGapCell q a m n x y gap
      (by omega) (by omega) hfit hleft hgap hright (c.val+i) (by omega)
    have hidx : a-1+(c.val+i)=a-1+c.val+i := by omega
    rw [hidx] at he
    exact he.trans (hsource.2 ⟨i,hi⟩)
  have hcollar := original_ports_and_boundary_digits_force_next_collar
    L q (a-1+c.val) t hAd (by omega) hsrc hlow hhigh hclock hwrap hdelay
  have hwclock : word (next t.val)=word (t.val+1) := by
    simpa only [Nat.mod_eq_of_lt t.isLt] using existingPrefixNextWordClock t.val
  have hcollar' : ∀ i,i<8→
      nextColumns q L
        (a-1+c.val+(rightFrameAt t.val).targetLeft.length+i)=
          (word (t.val+1)).getD i 0 := by
    intro i hi
    rw [←hwclock]
    exact hcollar i hi
  have hobs := outer_compatibility_preserves_margin_widths_and_tracks_growth
    L q a m n x y gap hAd hm hn hfit hend hx hy
    hleft hgap hright hflat hgrowth
  change G.length=gap.length+g ∧
    m≤a ∧ a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y) at hobs
  obtain ⟨hlen,hfitQ,hendQ,hleftQ,hgapQ,hrightQ⟩ := hobs
  obtain ⟨c',hc',hcoord,_⟩ :=
    actual_collar_has_observed_candidate
      (nextColumns q L) a m n (18-x) (18-y) G
      (a-1+c.val+(rightFrameAt t.val).targetLeft.length) (t.val+1)
      hm (by omega) hfitQ hleftQ hgapQ hrightQ
      (by omega) (by rw [hlen];omega) hcollar'
  have hposition : a-1+c'.val=
      a-1+c.val+(rightFrameAt t.val).targetLeft.length := hcoord.symm
  have hshift : c'.val=c.val+(rightFrameAt t.val).targetLeft.length := by omega
  have hphysical := actual_candidate_physical_edge
    L q a m n x y gap a m n (18-x) (18-y) G t c c'
    hAd hm hn hfit hend hx hy hleft hgap hright
    hm (by omega) hfitQ hendQ hleftQ hgapQ hrightQ hsource hc' hposition
  have hstep := observed_candidate_prefix_step
    L q a m n x y gap a m n (18-x) (18-y) G t c c'
    hAd hm hn hfit hend hx hy hleft hgap hright
    hm (by omega) hfitQ hendQ hleftQ hgapQ hrightQ hsource hc' hposition
  exact ⟨hlen,hendQ,hleftQ,hgapQ,hrightQ,c',hshift,hc',hphysical.1,hstep⟩

end NeutralNineCap.EightBulkWidthTrackingCandidate
