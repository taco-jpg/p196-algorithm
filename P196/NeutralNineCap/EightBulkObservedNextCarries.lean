import Lean.PrivateName
import P196.NeutralNineCap.EightBulkExteriorPortReset

/-! Exact next scans and guaranteed margin erosion from one original
gap observation. No target margins or next global clock are assumed. -/
namespace NeutralNineCap.EightBulkObservedNextCarries
open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkGapCollarCandidates
open NeutralNineCap.EightBulkObservedPhysicalTransition
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkOriginalPortContinuation
open NeutralNineCap.EightBulkExteriorPortReset

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingNextObservedStableReset" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkGapCollarCandidates
    `NeutralNineCap.EightBulkGapCollarCandidates.stable_reset))
macro "existingNextObservedForwardExit" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkExteriorPortReset
    `NeutralNineCap.EightBulkExteriorPortReset.actual_forward_exit))

def nextObservedLow (x y : Nat) (gap : List Nat) (g i : Nat) : Nat :=
  exitCarry (cells (observedOutput x y gap g) 0 i) (1-x/10)

def nextObservedHigh (x y : Nat) (gap : List Nat) (g i : Nat) : Nat :=
  exitCarry (cells (observedOutput x y gap g) i (gap.length+9-i)).reverse
    (1-y/10)

private theorem emitted_margin_reset (x b e : Nat)
    (hx : x=6 ∨ x=12) (hb : b≤1) (he : e≤1) :
    ((x+x/10)%10+(x+b)%10+e)/10=1-x/10 := by
  rcases hx with rfl|rfl <;> omega

private theorem margin_emission (L : Nat) (q : Nat→Nat)
    (i x : Nat) (hAd : Admissible L q) (hpos : 0<i) (hi : i<L)
    (hcell : q i=x) (hprevious : q (i-1)=x) (hlow : carry q i=x/10) :
    ∃ b : Nat,b≤1 ∧
      nextColumns q L i=(x+x/10)%10+(x+b)%10 := by
  have he := existingPortContinuationInterior L q hAd i hpos hi
  have hb := carry_bounded q L hAd.2.2.1
  by_cases hg : carry q L=0
  · refine ⟨carry q (L-(i+1)),hb _ (by omega),?_⟩
    simpa only [hcell,hlow,hg,ite_true] using he
  · refine ⟨carry q (L-i),hb _ (by omega),?_⟩
    simpa only [hcell,hprevious,hlow,hg,ite_false] using he

private theorem actual_next_buffer_seeds
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    carry (nextColumns q L) (a-1)=1-x/10 ∧
    carry (nextColumns q L) (nextWidth q L-(a+gap.length+8))=1-y/10 := by
  let Q : Nat→Nat := nextColumns q L
  let L' : Nat := nextWidth q L
  have hQ : Admissible L' Q := NormalizationBridge.admissible_next q L hAd
  have hwidth : L≤L' := by
    dsimp only [L',nextWidth]
    split <;> omega
  have hb := carry_bounded q L hAd.2.2.1
  have hbQ := carry_bounded Q L' hQ.2.2.1
  have hleftLow : carry q (a-2)=x/10 := by
    have hidx : a-2=(a-3)+1 := by omega
    rw [hidx]
    change (q (a-3)+carry q (a-3))/10=x/10
    rw [hleft (a-3) (by omega) (by omega)]
    exact existingNextObservedStableReset x _ hx (hb _ (by omega))
  have hleftCell : q (a-2)=x := hleft _ (by omega) (by omega)
  have hleftPrev : q (a-2-1)=x := hleft _ (by omega) (by omega)
  obtain ⟨bL,hbL,heL⟩ := margin_emission L q (a-2) x hAd
    (by omega) (by omega) hleftCell hleftPrev hleftLow
  have hrightLow : carry q (a+gap.length+8)=y/10 := by
    change (q (a+gap.length+7)+carry q (a+gap.length+7))/10=y/10
    rw [hright (a+gap.length+7) (by omega) (by omega)]
    exact existingNextObservedStableReset y _ hy (hb _ (by omega))
  have hrightCell : q (a+gap.length+8)=y := hright _ (by omega) (by omega)
  have hrightPrev : q (a+gap.length+8-1)=y :=
    hright _ (by omega) (by omega)
  obtain ⟨bR,hbR,heR⟩ := margin_emission L q (a+gap.length+8) y hAd
    (by omega) (by omega) hrightCell hrightPrev hrightLow
  constructor
  · have hidx : a-1=(a-2)+1 := by omega
    rw [hidx]
    change (nextColumns q L (a-2)+carry Q (a-2))/10=1-x/10
    rw [heL]
    exact emitted_margin_reset x bL (carry Q (a-2)) hx hbL
      (hbQ _ (by omega))
  · have he := (existingPortContinuationReverse L' Q hQ
      (a+gap.length+8) 1 (by omega)).1
    change (Q (a+gap.length+8)+carry Q (L'-(a+gap.length+8+1)))/10=
      carry Q (L'-(a+gap.length+8)) at he
    change carry Q (L'-(a+gap.length+8))=1-y/10
    apply he.symm.trans
    change (nextColumns q L (a+gap.length+8)+
      carry Q (L'-(a+gap.length+8+1)))/10=1-y/10
    rw [heR]
    exact emitted_margin_reset y bR (carry Q (L'-(a+gap.length+8+1)))
      hy hbR (hbQ _ (by omega))

/-- Both actual next-time scans are finite functions of the OLD
rich observation and actual old overflow. The initial bits are
derived from the old margins, with no Reset or target-margin premise. -/
theorem actual_observed_next_carries
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    ∀ i,i≤gap.length+9 →
      carry (nextColumns q L) (a-1+i)=
        nextObservedLow x y gap (carry q L) i ∧
      carry (nextColumns q L) (nextWidth q L-(a-1+i))=
        nextObservedHigh x y gap (carry q L) i := by
  let Q : Nat→Nat := nextColumns q L
  let L' : Nat := nextWidth q L
  have hQ : Admissible L' Q := NormalizationBridge.admissible_next q L hAd
  have hwidth : L≤L' := by
    dsimp only [L',nextWidth]
    split <;> omega
  have hseeds := actual_next_buffer_seeds L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hright
  have hout := actual_observed_buffer_output L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright
  intro i hi
  have hlowCells :
      cells Q (a-1) i=cells (observedOutput x y gap (carry q L)) 0 i := by
    apply existingPortContinuationCellsCongr
    intro d hd
    simpa only [Nat.zero_add] using hout d (by omega)
  have hhighCells :
      cells Q (a-1+i) (gap.length+9-i)=
        cells (observedOutput x y gap (carry q L)) i (gap.length+9-i) := by
    apply existingPortContinuationCellsCongr
    intro d hd
    have hidx : a-1+i+d=a-1+(i+d) := by omega
    rw [hidx]
    exact hout (i+d) (by omega)
  constructor
  · have he := existingNextObservedForwardExit Q (a-1) i
    rw [hlowCells] at he
    change exitCarry (cells (observedOutput x y gap (carry q L)) 0 i)
      (carry (nextColumns q L) (a-1))=
        carry (nextColumns q L) (a-1+i) at he
    rw [hseeds.1] at he
    exact he.symm
  · have he := (existingPortContinuationReverse L' Q hQ
      (a-1+i) (gap.length+9-i) (by omega)).1
    have hidx : a-1+i+(gap.length+9-i)=a+gap.length+8 := by omega
    rw [hidx,hhighCells] at he
    change exitCarry
      (cells (observedOutput x y gap (carry q L)) i (gap.length+9-i)).reverse
      (carry (nextColumns q L) (nextWidth q L-(a+gap.length+8)))=
        carry (nextColumns q L) (nextWidth q L-(a-1+i)) at he
    rw [hseeds.2] at he
    exact he.symm

/-- The two ports at the cropped candidate cut are explicit finite
checks. Equality with the next canonical ports is not inferred. -/
theorem actual_observed_next_ports_at_crop
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (t : Fin 304) (c : Fin (gap.length+1)) (hc : c.val+6≤gap.length)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    carry (nextColumns q L)
        (a-1+c.val+(rightFrameAt t.val).targetLeft.length)=
      nextObservedLow x y gap (carry q L)
        (c.val+(rightFrameAt t.val).targetLeft.length) ∧
    carry (nextColumns q L)
        (nextWidth q L-(a-1+c.val+(rightFrameAt t.val).targetLeft.length+8))=
      nextObservedHigh x y gap (carry q L)
        (c.val+(rightFrameAt t.val).targetLeft.length+8) := by
  have hcrop : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using (existingPortContinuationSchedule t).2.2.2
  have h := actual_observed_next_carries L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright
  have hlo := (h (c.val+(rightFrameAt t.val).targetLeft.length) (by omega)).1
  have hhi := (h (c.val+(rightFrameAt t.val).targetLeft.length+8) (by omega)).2
  constructor
  · have he : a-1+(c.val+(rightFrameAt t.val).targetLeft.length)=
        a-1+c.val+(rightFrameAt t.val).targetLeft.length := by omega
    simpa only [he] using hlo
  · have he : a-1+(c.val+(rightFrameAt t.val).targetLeft.length+8)=
        a-1+c.val+(rightFrameAt t.val).targetLeft.length+8 := by omega
    simpa only [he] using hhi

/-- A constant original margin flips 6 to12 and12 to6 on this
exact guaranteed interior. Nongrowth omits both end cells; growth
omits only the first. Boundary coincidences may enlarge this core. -/
theorem actual_constant_margin_interior
    (L : Nat) (q : Nat→Nat) (lo hi x : Nat)
    (hAd : Admissible L q) (hfit : hi≤L) (hx : x=6 ∨ x=12)
    (hmargin : ∀ r,lo≤r→r<hi→q r=x)
    (i : Nat) (hleft : lo+1≤i) (hright : i+1-carry q L<hi) :
    nextColumns q L i=18-x := by
  have hb := carry_bounded q L hAd.2.2.1
  have hgbit := hb L (by omega)
  have hipos : 0<i := by omega
  have hirow : i<L := by omega
  have hcell : q i=x := hmargin i (by omega) (by omega)
  have hprev : q (i-1)=x := hmargin (i-1) (by omega) (by omega)
  have hlow : carry q i=x/10 := by
    have he : i=(i-1)+1 := by omega
    rw [he]
    change (q (i-1)+carry q (i-1))/10=x/10
    rw [hprev]
    exact existingNextObservedStableReset x _ hx (hb _ (by omega))
  have hback (r : Nat) (hlo : lo≤r) (hr : r<hi) :
      carry q (L-r)=x/10 := by
    have he := (existingPortContinuationReverse L q hAd r 1 (by omega)).1
    change (q r+carry q (L-(r+1)))/10=carry q (L-r) at he
    apply he.symm.trans
    rw [hmargin r hlo hr]
    exact existingNextObservedStableReset x _ hx (hb _ (by omega))
  have he := existingPortContinuationInterior L q hAd i hipos hirow
  by_cases hg : carry q L=0
  · have hhigh : carry q (L-(i+1))=x/10 :=
      hback (i+1) (by omega) (by omega)
    simp only [hcell,hlow,hhigh,hg,ite_true] at he
    apply he.trans
    rcases hx with rfl|rfl <;> rfl
  · have hg1 : carry q L=1 := by omega
    have hhigh : carry q (L-i)=x/10 := hback i (by omega) (by omega)
    simp only [hcell,hprev,hlow,hhigh,hg,ite_false] at he
    apply he.trans
    rcases hx with rfl|rfl <;> rfl

/-- The two original margins supply exact guaranteed constant cores
in the next row. Their widths are m-2+g and n-2+g, where g is the
ACTUAL old global overflow. These are lower bounds on available
constant margins, not maximality claims. -/
theorem actual_observed_successor_margins
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    let g := carry q L
    (∀ i,a-m+1≤i→i<a-1+g→nextColumns q L i=18-x) ∧
    (∀ i,a+gap.length+1≤i→i<a+gap.length+n-1+g→
      nextColumns q L i=18-y) ∧
    (a-1+g)-(a-m+1)=m-2+g ∧
    (a+gap.length+n-1+g)-(a+gap.length+1)=n-2+g := by
  dsimp only
  have hg := carry_bounded q L hAd.2.2.1 L (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi hj
    exact actual_constant_margin_interior L q (a-m) a x
      hAd (by omega) hx hleft i hi (by omega)
  · intro i hi hj
    exact actual_constant_margin_interior L q (a+gap.length)
      (a+gap.length+n) y hAd hend hy hright i hi (by omega)
  · omega
  · omega

macro "existingNextObservedCellsLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_length))
macro "existingNextObservedCellsGetD" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkOriginalPortContinuation
    `NeutralNineCap.EightBulkOriginalPortContinuation.cells_getD))

/-- The emitted gap between the two guaranteed flipped margin cores.
It contains exactly w+2-g coefficients, with g the actual old overflow. -/
def nextObservedGap (x y : Nat) (gap : List Nat) (g : Nat) : List Nat :=
  cells (observedOutput x y gap g) g (gap.length+2-g)

/-- One original rich observation supplies a next rich observation,
with explicit diminished margins and an explicit finite emitted gap.
No target collar, next global overflow or lower bound restoring the
original eight/nine margin thresholds is assumed or concluded. -/
theorem actual_observed_successor_gap
    (L : Nat) (q : Nat→Nat) (a m n x y : Nat) (gap : List Nat)
    (hAd : Admissible L q)
    (hm : 8≤m) (hn : 9≤n) (hfit : m≤a)
    (hend : a+gap.length+n≤L)
    (hx : x=6 ∨ x=12) (hy : y=6 ∨ y=12)
    (hleft : ∀ i,a-m≤i→i<a→q i=x)
    (hgap : ∀ i,i<gap.length→q (a+i)=gap.getD i 0)
    (hright : ∀ i,a+gap.length≤i→i<a+gap.length+n→q i=y) :
    let g := carry q L
    let A := a-1+g
    let M := m-2+g
    let N := n-2+g
    let G := nextObservedGap x y gap g
    G.length=gap.length+2-g ∧
    M≤A ∧ A+G.length+N≤nextWidth q L ∧
    (∀ i,A-M≤i→i<A→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (A+i)=G.getD i 0) ∧
    (∀ i,A+G.length≤i→i<A+G.length+N→nextColumns q L i=18-y) := by
  let g := carry q L
  let A := a-1+g
  let M := m-2+g
  let N := n-2+g
  let G := nextObservedGap x y gap g
  change G.length=gap.length+2-g ∧
    M≤A ∧ A+G.length+N≤nextWidth q L ∧
    (∀ i,A-M≤i→i<A→nextColumns q L i=18-x) ∧
    (∀ i,i<G.length→nextColumns q L (A+i)=G.getD i 0) ∧
    (∀ i,A+G.length≤i→i<A+G.length+N→nextColumns q L i=18-y)
  have hg : g≤1 := carry_bounded q L hAd.2.2.1 L (by omega)
  have hwidth : L≤nextWidth q L := by
    unfold nextWidth
    split <;> omega
  have hlen : G.length=gap.length+2-g :=
    existingNextObservedCellsLength (observedOutput x y gap g)
      g (gap.length+2-g)
  have hleftStart : A-M=a-m+1 := by dsimp only [A,M];omega
  have hrightStart : A+G.length=a+gap.length+1 := by
    rw [hlen]
    dsimp only [A]
    omega
  have hrightEnd : A+G.length+N=a+gap.length+n-1+g := by
    rw [hlen]
    dsimp only [A,N]
    omega
  have hmarg := actual_observed_successor_margins L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hright
  have hout := actual_observed_buffer_output L q a m n x y gap
    hAd hm hn hfit hend hx hy hleft hgap hright
  refine ⟨hlen,?_,?_,?_,?_,?_⟩
  · dsimp only [M,A]
    omega
  · rw [hrightEnd]
    omega
  · intro i hi hj
    exact hmarg.1 i (by rw [←hleftStart];exact hi) hj
  · intro i hi
    have hib : i<gap.length+2-g := by simpa only [hlen] using hi
    have he := existingNextObservedCellsGetD (observedOutput x y gap g)
      g (gap.length+2-g) i hib
    change G.getD i 0=observedOutput x y gap g (g+i) at he
    rw [he]
    have hcoord : A+i=a-1+(g+i) := by dsimp only [A];omega
    rw [hcoord]
    exact hout (g+i) (by omega)
  · intro i hi hj
    exact hmarg.2.1 i (by rw [←hrightStart];exact hi)
      (by rw [←hrightEnd];exact hj)

end NeutralNineCap.EightBulkObservedNextCarries
