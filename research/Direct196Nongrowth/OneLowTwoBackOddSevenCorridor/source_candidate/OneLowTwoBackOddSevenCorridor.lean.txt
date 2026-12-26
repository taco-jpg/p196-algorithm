import P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing
import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

/-! A finite paired-nine corridor after the exact odd-seven return.
The SAME selected index lies below E. The unresolved U3 and separate
011/011 branches, and equality with the selected exit, remain explicit. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FourSmallPoint (u : Nat → Nat) (L k : Nat) : Prop :=
let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0))

def FourSmallIncoming (e u : Nat → Nat) (E L k : Nat) : Prop :=
let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0))) ∧
    carry e (E-(k-1))≤1 ∧ carry e (E-k)≤1 ∧
    carry e (E-(k+1))≤1 ∧ carry e (k+1)≤1 ∧
    e k+carry e (E-k)+3=u k+10*carry e (k+1) ∧
    u k≠2 ∧
    (    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0)) ∧
    (    (u k=3 ∧ ((e k=0 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=9 ∧ carry e (E-k)=1 ∧ carry e (E-(k+1))=1 ∧
        carry e (k+1)=1 ∧ carry e (E-(k-1))=1))) ∨
    (u k=4 ∧ ((e k=1 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1))))

def OneTenNineProfile (e u : Nat → Nat) (E L i : Nat) : Prop :=
(    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0) ∧
    carry e (E-(i-1))≤1 ∧ carry e (E-i)≤1 ∧
    carry e (E-(i+1))≤1 ∧ carry e (i+1)≤1 ∧
    u i+carry e (E-(i-1))=output e i+1+carry e (E-i) ∧
    e i+carry e (E-i)=8+10*carry e (i+1) ∧
    e i=8+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    ((e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1))

def BelowAncestorPairedStop
    (e u : Nat → Nat) (E L k selected n : Nat) : Prop :=
let previous := k+2*n
  let stop := previous+1
  MirroredPairFrame e u E L previous ∧
  stop≤selected ∧ stop<E ∧ u stop≠9 ∧
  (∀ r, r<n → MirroredPairRecord e u E L selected (k+2*r)) ∧
  (∀ j, k<j → j<stop → MirroredNinePoint u L j) ∧
  ((stop<selected ∧ MirroredThirdRow u L stop=9) ∨
    (stop=selected ∧
      (MirroredThirdRow u L stop=10 ∨
       MirroredThirdRow u L stop=11 ∨ MirroredThirdRow u L stop=14)))

def FourReturnCorridor (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let q := p+1
  e p=1+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧
  q<selected ∧ q<E ∧ selected-q<selected-p ∧
  OneTenNineProfile e u E L q ∧ MirroredPairFrame e u E L q ∧
  ∃ n, BelowAncestorPairedStop e u E L q selected n ∧
    selected-(q+2*n+1)<selected-p

def OddSevenFourBridge (e u : Nat → Nat) (E L k selected : Nat) : Prop :=
  let p := k+1
  p≤selected ∧ p<E ∧ selected-p<selected-k ∧
  FourSmallPoint u L p ∧ u p≠2 ∧
  ((p<selected ∧ MirroredThirdRow u L p=9 ∧ (u p=3 ∨ u p=4)) ∨
    (p=selected ∧
      ((u p=3 ∧ (MirroredThirdRow u L p=10 ∨ MirroredThirdRow u L p=11)) ∨
       (u p=4 ∧ MirroredThirdRow u L p=14)))) ∧
  (p<selected → FourSmallIncoming e u E L p) ∧
  (p<selected → u p=4 → FourReturnCorridor e u E L p selected)

private theorem exit_not_nine (v : Nat)
    (h : v=10 ∨ v=11 ∨ v=14) : v≠9 := by
  omega

private theorem rank_drops_two (selected k d : Nat)
    (hSize : selected-(k+1)=d) (hNext : k+3≤selected) :
    selected-((k+2)+1)<d := by
  omega

private theorem shifted_pair_index (k n : Nat) :
    k+2*(n+1)=(k+2)+2*n := by
  omega

private theorem advance_start (start k : Nat)
    (h : start≤k+1) : start≤(k+2)+1 := by
  omega

private theorem previous_pair_before_selected (k selected : Nat)
    (h : k+3≤selected) : k+2<selected := by
  omega

private theorem strictly_before (p selected : Nat)
    (h : p≤selected) (hne : p≠selected) : p<selected := by
  omega

private theorem beyond_two_columns (k j : Nat)
    (hj : k<j) (hFirst : j≠k+1) (hSecond : j≠k+2) :
    k+2<j := by
  omega

private theorem empty_initial_interval (k j : Nat)
    (hLower : k<j) (hUpper : j<k+1) : False := by
  omega

private theorem two_nine_columns_before_selected (Q : Nat → Nat)
    (p selected : Nat) (hBefore : p≤selected)
    (hExit : Q selected≠9) (hFirst : Q p=9)
    (hSecond : Q (p+1)=9) : p+2≤selected := by
  have hFirstNe : p≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hFirst
  have hSecondNe : p+1≠selected := by
    intro hEqual
    apply hExit
    simpa only [hEqual] using hSecond
  omega

private theorem pair_supplies_next_frame
    (e u : Nat → Nat) (E L k : Nat)
    (hPair : MirroredPairProfile e u E L k) :
    MirroredNinePoint u L (k+1) ∧ MirroredNinePoint u L (k+2) ∧
    MirroredPairFrame e u E L (k+2) := by
  have hFirst : MirroredNinePoint u L (k+1) := hPair.1
  obtain ⟨hSecond,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound,
    _hGrowth,_hBalance,hValue,hLow,_hCases⟩ := hPair.2.2
  have hSecondPoint : MirroredNinePoint u L (k+2) := hSecond
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hSecond
  exact ⟨hFirst,hSecondPoint,hValue,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem below_grown_width (E L p : Nat) (hLE : L=E+1)
    (h : p<E) : p<L := by omega

private theorem successor_below_selected (b selected E : Nat)
    (h : b+1<selected) (hSelected : selected<E) : b+2<E := by omega

private theorem point_successor_room (p selected E : Nat)
    (h : p<selected) (hSelected : selected<E) : p+1<E := by omega

private theorem successor_distance_decreases (k selected : Nat)
    (h : k<selected) : selected-(k+1)<selected-k := by omega

private theorem returned_stop_distance (p selected n : Nat)
    (h : (p+1)+2*n+1≤selected) :
    selected-((p+1)+2*n+1)<selected-p := by omega

private theorem after_current (k : Nat) : k+1≤(k+1)+1 := by omega

private theorem after_two_cursor (i : Nat) : i≤((i+1)+1)+1 := by omega

private theorem small_two_nine (u : Nat → Nat) (L p : Nat)
    (hPoint : FourSmallPoint u L p) (hTwo : u p=2) :
    MirroredThirdRow u L p=9 := by
  rcases hPoint.2.2.2 with h1 | h2 | h3 | h4 | h5 | h6
  · exact h1.2.2.2.1
  · exact False.elim ((by decide : (2:Nat)≠3) (hTwo.symm.trans h2.1))
  · exact False.elim ((by decide : (2:Nat)≠3) (hTwo.symm.trans h3.1))
  · exact False.elim ((by decide : (2:Nat)≠3) (hTwo.symm.trans h4.1))
  · exact False.elim ((by decide : (2:Nat)≠4) (hTwo.symm.trans h5.1))
  · exact False.elim ((by decide : (2:Nat)≠4) (hTwo.symm.trans h6.1))

private theorem small_strict_values (u : Nat → Nat) (L p : Nat)
    (hPoint : FourSmallPoint u L p) (hNoTwo : u p≠2)
    (hNine : MirroredThirdRow u L p=9) : u p=3 ∨ u p=4 := by
  rcases hPoint.2.2.2 with h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim (hNoTwo h1.1)
  · exact Or.inl h2.1
  · exact False.elim ((by decide : (9:Nat)≠10) (hNine.symm.trans h3.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠11) (hNine.symm.trans h4.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hNine.symm.trans h5.2.2.2.1))
  · exact Or.inr h6.1

private theorem small_exit_values (u : Nat → Nat) (L p : Nat)
    (hPoint : FourSmallPoint u L p)
    (hExit : MirroredThirdRow u L p=10 ∨ MirroredThirdRow u L p=11 ∨
      MirroredThirdRow u L p=14) :
    (u p=3 ∧ (MirroredThirdRow u L p=10 ∨ MirroredThirdRow u L p=11)) ∨
    (u p=4 ∧ MirroredThirdRow u L p=14) := by
  have hNotNine := exit_not_nine (MirroredThirdRow u L p) hExit
  rcases hPoint.2.2.2 with h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim (hNotNine h1.2.2.2.1)
  · exact False.elim (hNotNine h2.2.2.2.1)
  · exact Or.inl ⟨h3.1,Or.inl h3.2.2.2.1⟩
  · exact Or.inl ⟨h4.1,Or.inr h4.2.2.2.1⟩
  · exact Or.inr ⟨h5.1,h5.2.2.2.1⟩
  · exact False.elim (hNotNine h6.2.2.2.1)

private theorem small_four_nine_ports (u : Nat → Nat) (L p : Nat)
    (hPoint : FourSmallPoint u L p) (hFour : u p=4)
    (hNine : MirroredThirdRow u L p=9) :
    carry u (p+1)=0 ∧ carry u (L-(p+1))=1 ∧
    carry (nextColumns u L) (p+1)=1 ∧
    carry (nextColumns u L) (L-(p+1))=0 ∧
    carry (nextColumns (nextColumns u L) L) (p+1)=0 ∧
    carry (nextColumns (nextColumns u L) L) (L-(p+1))=1 := by
  rcases hPoint.2.2.2 with h1 | h2 | h3 | h4 | h5 | h6
  · exact False.elim ((by decide : (4:Nat)≠2) (hFour.symm.trans h1.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h2.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h3.1))
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans h4.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hNine.symm.trans h5.2.2.2.1))
  · obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := h6
    exact ⟨hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem incoming_excludes_two (e u : Nat → Nat) (E L p : Nat)
    (h : FourSmallIncoming e u E L p) : u p≠2 := by
  obtain ⟨_hPoint,_hPrevious,_hBack,_hInner,_hLow,_hBalance,hNoTwo,_hRows,_hIncoming⟩ := h
  exact hNoTwo

private theorem four_incoming_matched (e u : Nat → Nat) (E L p : Nat)
    (h : FourSmallIncoming e u E L p) (hFour : u p=4) :
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) := by
  obtain ⟨_hPoint,_hPrevious,_hBack,_hInner,_hLow,_hBalance,_hNoTwo,_hRows,hIncoming⟩ := h
  rcases hIncoming with ⟨hThree,_hThreeCases⟩ | ⟨_hFour,hCases⟩
  · exact False.elim ((by decide : (4:Nat)≠3) (hFour.symm.trans hThree))
  · rcases hCases with ⟨hA,hB,hLow⟩ | ⟨hA,hB,hLow⟩
    · exact ⟨by rw [hA,hB],hLow.trans hB.symm⟩
    · exact ⟨by rw [hA,hB],hLow.trans hB.symm⟩

private theorem inlet_supplies_frame (e u : Nat → Nat) (E L q : Nat)
    (h : OneTenNineProfile e u E L q) :
    MirroredNinePoint u L q ∧ MirroredPairFrame e u E L q := by
  obtain ⟨hPoint,_hPrevious,_hBack,_hInner,_hLow,_hGrowth,_hBalance,hValue,hMatched,_hAliases⟩ := h
  have hPointCopy := hPoint
  obtain ⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hPointCopy
  exact ⟨hPoint,hValue,hMatched,hUL,hUB,hTL,hTB,hRL,hRB⟩

private theorem seven_reentry_fields (x t r q eta theta phi : Nat)
    (hRows : OddSevenNextRows x t r q eta theta phi) (hSeven : x=7) :
    t=14 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 := by
  rcases hRows with h1 | h2 | h3 | h4 | h5
  · exact h1.2
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h2.1))
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h3.1))
  · exact False.elim ((by decide : (7:Nat)≠8) (hSeven.symm.trans h4.1))
  · exact False.elim ((by decide : (7:Nat)≠9) (hSeven.symm.trans h5.1))

theorem mirrored_paired_first_non_nine_below_ancestor
    (e u : Nat → Nat) (E L k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : MirroredPairFrame e u E L k)
    (hBefore : k+1≤selected) (hSelectedE : selected<E)
    (hPrefix : ∀ j, k+1≤j → j<selected → MirroredThirdRow u L j=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    ∃ n, BelowAncestorPairedStop e u E L k selected n := by
  have hInside : selected<L := below_grown_width E L selected hLE hSelectedE
  have hExitNotNine : MirroredThirdRow u L selected≠9 :=
    exit_not_nine (MirroredThirdRow u L selected) hExit
  have hgo : ∀ d b, selected-(b+1)=d →
      MirroredPairFrame e u E L b → b+1≤selected → k+1≤b+1 →
      ∃ n, BelowAncestorPairedStop e u E L b selected n := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro b hSize hAt hCursor hFrom
      have hp : b+1<L := Nat.lt_of_le_of_lt hCursor hInside
      have hpE : b+1<E := Nat.lt_of_le_of_lt hCursor hSelectedE
      have hAtCopy := hAt
      obtain ⟨hEPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hAtCopy
      by_cases hUNine : u (b+1)=9
      · have hUpper : u (b+1)≤10 := by rw [hUNine]; decide
        have hFirstProbe : MirroredNinePoint u L (b+1) :=
          ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet
            u L (b+1) hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
        have hFirstQ : MirroredThirdRow u L (b+1)=9 := hFirstProbe.2.2.2.1
        have hStrict : b+1<selected :=
          nine_before_selected (MirroredThirdRow u L) (b+1) selected hCursor hFirstQ hExit
        have hRoom : b+2<E := successor_below_selected b selected E hStrict hSelectedE
        have hPair : MirroredPairProfile e u E L b :=
          ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
            e u E L b he hu hLE heg heu hRoom hEPrevious hELow
            hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
        obtain ⟨hFirst,hSecond,hNextFrame⟩ := pair_supplies_next_frame e u E L b hPair
        have hSecondQ : MirroredThirdRow u L (b+2)=9 := hSecond.2.2.2.1
        have hNextBefore : b+3≤selected :=
          two_nine_columns_before_selected (MirroredThirdRow u L)
            (b+1) selected hCursor hExitNotNine hFirstQ hSecondQ
        have hDrop : selected-((b+2)+1)<d :=
          rank_drops_two selected b d hSize hNextBefore
        obtain ⟨n,hRest⟩ :=
          ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame
            hNextBefore (advance_start (k+1) b hFrom)
        obtain ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNonNine,
          hEarlierPairs,hEarlierPoints,hFinalPosition⟩ := hRest
        refine ⟨n+1,?_⟩
        unfold BelowAncestorPairedStop
        dsimp only
        rw [shifted_pair_index b n]
        refine ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNonNine,?_,?_,hFinalPosition⟩
        · intro r hr
          cases r with
          | zero =>
            exact ⟨hAt,hRoom,previous_pair_before_selected b selected hNextBefore,hPair⟩
          | succ r =>
            have hrn : r<n := Nat.lt_of_succ_lt_succ hr
            have hOld := hEarlierPairs r hrn
            simpa only [Nat.succ_eq_add_one,shifted_pair_index b r] using hOld
        · intro j hLower hUpper
          by_cases hFirstIndex : j=b+1
          · simpa only [hFirstIndex] using hFirst
          · by_cases hSecondIndex : j=b+2
            · simpa only [hSecondIndex] using hSecond
            · exact hEarlierPoints j
                (beyond_two_columns b j hLower hFirstIndex hSecondIndex) hUpper
      · refine ⟨0,?_⟩
        change MirroredPairFrame e u E L b ∧
          b+1≤selected ∧ b+1<E ∧ u (b+1)≠9 ∧
          (∀ r, r<0 → MirroredPairRecord e u E L selected (b+2*r)) ∧
          (∀ j, b<j → j<b+1 → MirroredNinePoint u L j) ∧
          ((b+1<selected ∧ MirroredThirdRow u L (b+1)=9) ∨
            (b+1=selected ∧
              (MirroredThirdRow u L (b+1)=10 ∨
               MirroredThirdRow u L (b+1)=11 ∨
               MirroredThirdRow u L (b+1)=14)))
        refine ⟨hAt,hCursor,hpE,hUNine,?_,?_,?_⟩
        · intro r hr
          exact False.elim ((Nat.not_lt_zero r) hr)
        · intro j hLower hUpper
          exact False.elim (empty_initial_interval b j hLower hUpper)
        · by_cases hEqual : b+1=selected
          · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExit⟩
          · have hStrict : b+1<selected := strictly_before (b+1) selected hCursor hEqual
            exact Or.inl ⟨hStrict,hPrefix (b+1) hFrom hStrict⟩
  exact hgo (selected-(k+1)) k rfl hFrame hBefore (Nat.le_refl (k+1))

theorem physical_seven_four_paired_bridge
    (e u : Nat → Nat) (E L k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hEPrevious : e k=3+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=0)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hBefore : k<selected) (hSelectedE : selected<E)
    (hPrefix : ∀ j, k+1≤j → j<selected → MirroredThirdRow u L j=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    OddSevenFourBridge e u E L k selected := by
  let p := k+1
  have hPLe : p≤selected := Nat.succ_le_of_lt hBefore
  have hPE : p<E := Nat.lt_of_le_of_lt hPLe hSelectedE
  have hPL : p<L := below_grown_width E L p hLE hPE
  have hP0 : 0<p := Nat.zero_lt_succ k
  have hPred : p-1=k := Nat.add_sub_cancel k 1
  have hPrevious : e (p-1)=3+9*carry e (E-(p-1)) := by
    rw [hPred]
    exact hEPrevious
  have hLowPrevious : carry e p=carry e (E-(p-1)) := by
    rw [hPred]
    exact hELow
  have hCover : MirroredThirdRow u L p=9 ∨ MirroredThirdRow u L p=10 ∨
      MirroredThirdRow u L p=11 ∨ MirroredThirdRow u L p=14 :=
    same_selected_cover (MirroredThirdRow u L) p p selected
      (Nat.le_refl p) hPLe hPrefix hExit
  have hPoint : FourSmallPoint u L p :=
    ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_low_zero_one_rows
      u L p hu hPL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hIncoming : p<selected → FourSmallIncoming e u E L p := by
    intro hStrict
    have hRoom : p+1<E := point_successor_room p selected E hStrict hSelectedE
    exact ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_four_incoming_rows
      e u E L p he hu hLE heg heu hP0 hRoom hPrevious hLowPrevious
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hNoTwo : u p≠2 := by
    intro hTwo
    have hNine : MirroredThirdRow u L p=9 := small_two_nine u L p hPoint hTwo
    have hStrict : p<selected :=
      nine_before_selected (MirroredThirdRow u L) p selected hPLe hNine hExit
    exact incoming_excludes_two e u E L p (hIncoming hStrict) hTwo
  have hPosition :
      (p<selected ∧ MirroredThirdRow u L p=9 ∧ (u p=3 ∨ u p=4)) ∨
      (p=selected ∧
        ((u p=3 ∧ (MirroredThirdRow u L p=10 ∨ MirroredThirdRow u L p=11)) ∨
         (u p=4 ∧ MirroredThirdRow u L p=14))) := by
    by_cases hEqual : p=selected
    · have hAt : MirroredThirdRow u L p=10 ∨ MirroredThirdRow u L p=11 ∨
          MirroredThirdRow u L p=14 := by simpa only [hEqual] using hExit
      exact Or.inr ⟨hEqual,small_exit_values u L p hPoint hAt⟩
    · have hStrict : p<selected := strictly_before p selected hPLe hEqual
      have hNine : MirroredThirdRow u L p=9 := hPrefix p (Nat.le_refl p) hStrict
      exact Or.inl ⟨hStrict,hNine,small_strict_values u L p hPoint hNoTwo hNine⟩
  refine ⟨hPLe,hPE,successor_distance_decreases k selected hBefore,
    hPoint,hNoTwo,hPosition,hIncoming,?_⟩
  intro hStrict hFour
  let q := p+1
  have hNine : MirroredThirdRow u L p=9 := hPrefix p (Nat.le_refl p) hStrict
  obtain ⟨hNextUL,hNextUB,hNextTL,hNextTB,hNextRL,hNextRB⟩ :=
    small_four_nine_ports u L p hPoint hFour hNine
  have hIncomingAt := hIncoming hStrict
  obtain ⟨hEOne,hMatched⟩ := four_incoming_matched e u E L p hIncomingAt hFour
  have hQLe : q≤selected := Nat.succ_le_of_lt hStrict
  have hQE : q<E := Nat.lt_of_le_of_lt hQLe hSelectedE
  have hQ0 : 0<q := Nat.zero_lt_succ p
  have hPredQ : q-1=p := Nat.add_sub_cancel p 1
  have hPreviousQ : e (q-1)=1+9*carry e (E-(q-1)) := by
    rw [hPredQ]
    exact hEOne
  have hLowQ : carry e q=carry e (E-(q-1)) := by
    rw [hPredQ]
    exact hMatched
  have hInlet : OneTenNineProfile e u E L q :=
    ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine
      e u E L q he hu hLE heg heu hQ0 hQE hPreviousQ hLowQ
      hU0 hT0 hR0 hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
  obtain ⟨hNinePoint,hFrame⟩ := inlet_supplies_frame e u E L q hInlet
  have hQNine : MirroredThirdRow u L q=9 := hNinePoint.2.2.2.1
  have hQStrict : q<selected :=
    nine_before_selected (MirroredThirdRow u L) q selected hQLe hQNine hExit
  have hNextLe : q+1≤selected := Nat.succ_le_of_lt hQStrict
  have hFuturePrefix : ∀ j, q+1≤j → j<selected → MirroredThirdRow u L j=9 := by
    intro j hLower hUpper
    exact hPrefix j (Nat.le_trans (Nat.le_succ p)
      (Nat.le_trans (Nat.le_succ q) hLower)) hUpper
  obtain ⟨n,hStop⟩ := mirrored_paired_first_non_nine_below_ancestor
    e u E L q selected he hu hLE heg heu hU0 hT0 hR0 hFrame hNextLe
    hSelectedE hFuturePrefix hExit
  have hStopLe : q+2*n+1≤selected := hStop.2.1
  exact ⟨hEOne,hMatched,hQStrict,hQE,
    successor_distance_decreases p selected hStrict,hInlet,hFrame,n,hStop,
    returned_stop_distance p selected n hStopLe⟩

theorem selected_odd_seven_four_corridor
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
  (((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected)) ∧
  (u (i+1)=7 → u (i+2)=7 → OddSevenFourBridge e u E L (i+2) selected) := by
  have hParent := selected_odd_seven_eight_following e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirstSeven hSecondSeven
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hFollowing : OddSevenFollowing e u E L i selected := hParent.2.1 hFirstSeven
  obtain ⟨_hJStrict,hKLe,_hKE,_hRank,_hUJ,_hTJ,_hRJ,_hQJ,
    _hULK,_hTLK,_hRLK,_hUBK,_hTBK,_hRBK,_hEJ,_hLowK,
    _hLower,_hUpper,hPoint,hECurrent,hCurrentMatched,_hPosition⟩ := hFollowing
  have hSevenAt : u k=7 := hSecondSeven
  have hPointAt : OddSevenPoint u L k := hPoint
  obtain ⟨hRows,hOutU,hOutT,hOutR⟩ := hPointAt
  have hRowsAt : OddSevenNextRows (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) := hRows
  have hOutUAt : carry u (k+1)=u k/10 := hOutU
  have hOutTAt : carry T (k+1)=(T k+1)/10 := hOutT
  have hOutRAt : carry R (k+1)=R k/10 := hOutR
  have hEAt : e k=(u k-4)+9*carry e (E-k) := hECurrent
  have hLowAt : carry e (k+1)=carry e (E-k) := hCurrentMatched
  obtain ⟨hTK,hRK,hQK,hNextUB,hNextTB,hNextRB⟩ :=
    seven_reentry_fields (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRowsAt hSevenAt
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hKStrict : k<selected := nine_before_selected Q k selected hKLe hQK hExitAt
  have hNextUL : carry u (k+1)=0 := calc
    carry u (k+1)=u k/10 := hOutUAt
    _=0 := by rw [hSevenAt]
  have hNextTL : carry T (k+1)=1 := calc
    carry T (k+1)=(T k+1)/10 := hOutTAt
    _=1 := by rw [hTK]
  have hNextRL : carry R (k+1)=0 := calc
    carry R (k+1)=R k/10 := hOutRAt
    _=0 := by rw [hRK]
  have hEThree : e k=3+9*carry e (E-k) := calc
    e k=(u k-4)+9*carry e (E-k) := hEAt
    _=3+9*carry e (E-k) := by rw [hSevenAt]
  have hTailPrefix : ∀ n, k+1≤n → n<selected → MirroredThirdRow u L n=9 := by
    intro n hLower hUpper
    exact hPrefix n (Nat.le_trans (after_two_cursor i) hLower) hUpper
  exact physical_seven_four_paired_bridge e u E L k selected
    he hu hEL heg heu hU0 hT0 hR0 hEThree hLowAt
    hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB hKStrict hSelectedRoom
    hTailPrefix hExitAt


end P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
