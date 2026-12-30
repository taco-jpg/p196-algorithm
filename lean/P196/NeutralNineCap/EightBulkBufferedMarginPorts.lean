import Lean.PrivateName
import P196.NeutralNineCap.EightBulkOuterMarginCompatibility

/-! Actual source guard cells supply the four boundary ports needed by
width-tracking margins. The protected-core adapter consumes the exact
finite surviving intervals of an existing physical history; it neither
constructs a new carry schedule nor assumes a target collar. No infinite
reserve, global-clock identification, or E8 collar incidence is asserted. -/
namespace NeutralNineCap.EightBulkBufferedMarginPorts

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkObservedPhysicalTransition
open NeutralNineCap.EightBulkOriginalPortContinuation
open NeutralNineCap.EightBulkObservedNextCarries
open NeutralNineCap.EightBulkOuterMarginCompatibility

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingBufferedMarginReverseReset" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOuterMarginCompatibility
    `NeutralNineCap.EightBulkOuterMarginCompatibility.actual_reverse_label_reset))

private theorem forward_guard_reset
    (L : Nat) (q : Nat→Nat) (i x : Nat)
    (hAd : Admissible L q) (hpos : 0<i) (hi : i≤L)
    (hx : x=6 ∨ x=12) (hcell : q (i-1)=x) :
    carry q i=x/10 := by
  have hidx : i=(i-1)+1 := by omega
  rw [hidx]
  change (q (i-1)+carry q (i-1))/10=x/10
  rw [hcell]
  exact existingNextObservedStableReset x _ hx
    (carry_bounded q L hAd.2.2.1 _ (by omega))

/-- One actual matching cell beyond each end of the two chosen margins
fixes all four original scans. The two inner guards are the first and
last gap cells; no terminal scan value is assumed. -/
theorem four_guard_cells_force_original_outer_ports
    (L : Nat) (q : Nat→Nat) (a m n w x y : Nat)
    (hAd : Admissible L q) (hpos : 0<a-m) (hend : a+w+n<L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hguard : q (a-m-1)=x ∧ q a=x ∧
      q (a+w-1)=y ∧ q (a+w+n)=y) :
    carry q (a-m)=x/10 ∧ carry q (L-a)=x/10 ∧
    carry q (a+w)=y/10 ∧ carry q (L-(a+w+n))=y/10 := by
  refine ⟨forward_guard_reset L q (a-m) x hAd hpos (by omega) hx
    hguard.1,?_,?_,?_⟩
  · exact existingBufferedMarginReverseReset L q a x hAd
      (by omega) hx hguard.2.1
  · exact forward_guard_reset L q (a+w) y hAd
      (by omega) (by omega) hy hguard.2.2.1
  · exact existingBufferedMarginReverseReset L q (a+w+n) y hAd
      hend hy hguard.2.2.2

/-- The same four actual guard cells supply both nongrowth ports and
the two original growth-boundary tests. Thus the entire chosen margins
keep their widths while the actual gap gains exactly the old overflow.
No target observation or next-time guard is a premise. -/
theorem buffered_cells_preserve_width_tracking_observation
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q) (hm : 8≤m) (hn : 9≤n)
    (hpos : 0<a-m) (hend : a+gap.length+n<L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y)
    (hguard : q (a-m-1)=x ∧ q a=x ∧
      q (a+gap.length-1)=y ∧ q (a+gap.length+n)=y) :
    let g := carry q L
    let G := widthTrackingGap x y gap g
    G.length=gap.length+g ∧
    m≤a ∧ a+G.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (a+i)=G.getD i 0) ∧
    (∀ i,a+G.length≤i→i<a+G.length+n→nextColumns q L i=18-y) := by
  have hp := four_guard_cells_force_original_outer_ports L q a m n
    gap.length x y hAd hpos hend hx hy hguard
  exact outer_compatibility_preserves_margin_widths_and_tracks_growth
    L q a m n x y gap hAd hm hn (by omega) (by omega) hx hy
    hleft hgap hright (fun _ => hp)
    (fun _ => ⟨hpos,hend,Or.inl hguard.1,Or.inl hguard.2.2.2⟩)

/-- A per-time adapter for existing protected physical cores. At any
d≤K, a left core starting s+d with width m+2+2K-2d+G and a right core
starting r+d with width n+2+2K-2d+G contain the SAME fixed left cut
a=s+K+1+m and right cut r+K+1+G, including all four guard cells.
For an actual protected history, G is its accumulated actual growth;
the history and its core-survival theorem are not redefined here. -/
theorem protected_cores_supply_width_tracking_observation
    (L : Nat) (q : Nat→Nat) (s r m n K d G x y : Nat)
    (hAd : Admissible L q) (hm : 8≤m) (hn : 9≤n) (hd : d≤K)
    (horder : s+(m+2+2*K)≤r)
    (hfit : r+d+(n+2+2*K-2*d+G)≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleftCore : ∀ i,s+d≤i→i<s+d+(m+2+2*K-2*d+G)→q i=x)
    (hrightCore : ∀ i,r+d≤i→i<r+d+(n+2+2*K-2*d+G)→q i=y) :
    let a := s+K+1+m
    let w := (r+K+1+G)-a
    let gap := cells q a w
    let g := carry q L
    let nextGap := widthTrackingGap x y gap g
    gap.length=w ∧ nextGap.length=w+g ∧
    m≤a ∧ a+nextGap.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<nextGap.length→nextColumns q L (a+i)=nextGap.getD i 0) ∧
    (∀ i,a+nextGap.length≤i→i<a+nextGap.length+n→
      nextColumns q L i=18-y) := by
  let a := s+K+1+m
  let b := r+K+1+G
  let w := b-a
  let gap := cells q a w
  let g := carry q L
  let nextGap := widthTrackingGap x y gap g
  change gap.length=w ∧ nextGap.length=w+g ∧
    m≤a ∧ a+nextGap.length+n≤nextWidth q L ∧
    (∀ i,a-m≤i→i<a→nextColumns q L i=18-x) ∧
    (∀ i,i<nextGap.length→nextColumns q L (a+i)=nextGap.getD i 0) ∧
    (∀ i,a+nextGap.length≤i→i<a+nextGap.length+n→
      nextColumns q L i=18-y)
  have hleftWidth : 2*d≤m+2+2*K := by omega
  have hrightWidth : 2*d≤n+2+2*K := by omega
  have hleftLo : s+d≤a-m-1 := by dsimp only [a]; omega
  have hleftHi : a<s+d+(m+2+2*K-2*d+G) := by
    dsimp only [a]
    omega
  have hrightLo : r+d≤b-1 := by dsimp only [b]; omega
  have hrightHi : b+n<r+d+(n+2+2*K-2*d+G) := by
    dsimp only [b]
    omega
  have hpos : 0<a-m := by dsimp only [a]; omega
  have hab : a≤b := by dsimp only [a,b]; omega
  have hsum : a+w=b := by dsimp only [w]; omega
  have hlen : gap.length=w := existingNextObservedCellsLength q a w
  have hend : a+gap.length+n<L := by rw [hlen,hsum]; omega
  have hleft : ∀ i,a-m≤i→i<a→q i=x := by
    intro i hi hj
    exact hleftCore i (by omega) (by omega)
  have hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y := by
    intro i hi hj
    rw [hlen,hsum] at hi hj
    exact hrightCore i (by omega) (by omega)
  have hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0 := by
    intro i hi
    have hi' : i<w := by simpa only [hlen] using hi
    exact (existingNextObservedCellsGetD q a w i hi').symm
  have hguard : q (a-m-1)=x ∧ q a=x ∧
      q (a+gap.length-1)=y ∧ q (a+gap.length+n)=y := by
    refine ⟨hleftCore _ hleftLo (by omega),
      hleftCore _ (by omega) hleftHi,?_,?_⟩
    · rw [hlen,hsum]
      exact hrightCore _ hrightLo (by omega)
    · rw [hlen,hsum]
      exact hrightCore _ (by omega) hrightHi
  have hout := buffered_cells_preserve_width_tracking_observation
    L q a m n x y gap hAd hm hn hpos hend hx hy hleft hgap hright hguard
  refine ⟨hlen,?_⟩
  simpa only [hlen] using hout

#print axioms four_guard_cells_force_original_outer_ports
#print axioms buffered_cells_preserve_width_tracking_observation
#print axioms protected_cores_supply_width_tracking_observation
end NeutralNineCap.EightBulkBufferedMarginPorts
