import P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier
import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit

/- The complete25-domain parent is retained. The paired-return branch uses
   its existing initial-digit guards and the same selected prefix. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn
open P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame
open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def BaseOnePairedPrefixReturn
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOnePairedReturn e u E L origin currentStop selected ∧
  ∃ pairedN,
    MirroredSelectedPrefix u L (currentStop+5) selected ∧
    MirroredPairedStop e u E L (currentStop+4) selected pairedN ∧
    BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN ∧
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin ∧
    (selected=E → currentStop+4+2*pairedN+1<selected)

def BaseOnePairedFrontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat) : Prop :=
  BaseOneStopFrontier e u E L origin currentStop selected ∧
  (u 0=1 → u 1=7 → u currentStop=4 →
    u (currentStop+1)=7 → u (currentStop+2)=7 →
    currentStop+3<selected → u (currentStop+3)=4 →
    BaseOnePairedPrefixReturn e u E L origin currentStop selected)

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem successor_distance_decreases (k selected : Nat)
    (h : k<selected) : selected-(k+1)<selected-k := by omega

private theorem returned_stop_distance (p selected n : Nat)
    (h : (p+1)+2*n+1≤selected) :
    selected-((p+1)+2*n+1)<selected-p := by omega

private theorem after_two_cursor (i : Nat) : i≤((i+1)+1)+1 := by omega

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

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i = (q i + carry q i) % 10 +
      (q i + carry q (L-(i+1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L-1-i = L-(i+1) := by omega
  simpa only [he] using h

private theorem prefix_one_seven_t_carry_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 2≤L) (hU0 : carry u L=0) (hZero : u 0=1) (hOne : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hBack0 := carry_bounded u L hu.2.2.1 (L-(0+1)) (Nat.sub_le L (0+1))
  have hBack1 := carry_bounded u L hu.2.2.1 (L-(1+1)) (Nat.sub_le L (1+1))
  have hULow1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hZero]
  have hEmission0 := ng_emission u L 0 hu (by omega) hU0
  have hEmission1 := ng_emission u L 1 hu (by omega) hU0
  rw [hZero] at hEmission0
  rw [hOne,hULow1] at hEmission1
  have hTBounds0 : 2≤T 0 ∧ T 0≤3 := by
    change T 0=(1+0)%10+(1+carry u (L-(0+1)))%10 at hEmission0
    omega
  have hTBounds1 : 14≤T 1 ∧ T 1≤15 := by
    change T 1=(7+0)%10+(7+carry u (L-(1+1)))%10 at hEmission1
    omega
  have hTLow1 : carry T 1=0 := by
    change (T 0+0)/10=0
    omega
  change (T 1+carry T 1)/10=1
  rw [hTLow1]
  omega

private theorem stop_rank_below_origin
    (origin currentStop selected pairedN : Nat)
    (hOrigin : origin<currentStop)
    (hStop : currentStop+4+2*pairedN+1≤selected) :
    selected-(currentStop+4+2*pairedN+1)<selected-currentStop ∧
    selected-(currentStop+4+2*pairedN+1)<selected-origin := by
  omega

private theorem selected_le_ancestor
    (E L selected : Nat) (hEL : L=E+1) (hSelected : selected<L) :
    selected≤E := by
  omega

private theorem width_at_least_two
    (E L currentStop : Nat) (hEL : L=E+1)
    (hPositive : 0<currentStop) (hCurrent : currentStop<E) : 2≤L := by
  omega

private theorem below_successor_room
    (cursor E : Nat) (hRoom : cursor+1<E) : cursor<E := by
  omega

private theorem same_stop_below_ancestor
    (e u : Nat → Nat) (E L k selected pairedN : Nat)
    (hStop : MirroredPairedStop e u E L k selected pairedN) :
    BelowAncestorPairedStop e u E L k selected pairedN := by
  obtain ⟨hFrame,hBefore,hRoom,hNonNine,hPairs,hPoints,hPosition⟩ := hStop
  exact ⟨hFrame,hBefore,below_successor_room (k+2*pairedN+1) E hRoom,
    hNonNine,hPairs,hPoints,hPosition⟩

private theorem paired_four_return_from_prefix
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
    (hBefore : k<selected) (hSelectedL : selected<L)
    (hPrefix : ∀ j, k+1≤j → j<selected → MirroredThirdRow u L j=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hFirst : u 0=1)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hStrict : k+1<selected) (hFour : u (k+1)=4) :
    OddSevenFourBridge e u E L k selected ∧
    FourReturnCorridor e u E L (k+1) selected ∧
    ∃ pairedN,
      MirroredSelectedPrefix u L (k+3) selected ∧
      MirroredPairedStop e u E L (k+2) selected pairedN ∧
      BelowAncestorPairedStop e u E L (k+2) selected pairedN ∧
      selected-(k+2+2*pairedN+1)<selected-(k+1) := by
  let p := k+1
  let q := p+1
  have hSelectedLe : selected≤E := selected_le_ancestor E L selected hLE hSelectedL
  have hPLe : p≤selected := Nat.succ_le_of_lt hBefore
  have hPE : p<E := Nat.lt_of_lt_of_le hStrict hSelectedLe
  have hPL : p<L := Nat.lt_of_le_of_lt hPLe hSelectedL
  have hP0 : 0<p := Nat.zero_lt_succ k
  have hPred : p-1=k := Nat.add_sub_cancel k 1
  have hPrevious : e (p-1)=3+9*carry e (E-(p-1)) := by
    rw [hPred]
    exact hEPrevious
  have hLowPrevious : carry e p=carry e (E-(p-1)) := by
    rw [hPred]
    exact hELow
  have hNine : MirroredThirdRow u L p=9 := hPrefix p (Nat.le_refl p) hStrict
  have hCover : MirroredThirdRow u L p=9 ∨ MirroredThirdRow u L p=10 ∨
      MirroredThirdRow u L p=11 ∨ MirroredThirdRow u L p=14 := Or.inl hNine
  have hPoint : FourSmallPoint u L p :=
    ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_low_zero_one_rows
      u L p hu hPL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  obtain ⟨hNextUL,hNextUB,hNextTL,hNextTB,hNextRL,hNextRB⟩ :=
    small_four_nine_ports u L p hPoint hFour hNine
  have hQLe : q≤selected := Nat.succ_le_of_lt hStrict
  have hQE : q<E := one_or_successor_back_is_interior u E L q hu hLE
    hU0 hFirst (Nat.le_trans hQLe hSelectedLe) (Or.inl hNextUB)
  have hIncomingAt : FourSmallIncoming e u E L p :=
    ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_four_incoming_rows
      e u E L p he hu hLE heg heu hP0 hQE hPrevious hLowPrevious
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover
  have hNoTwo : u p≠2 := incoming_excludes_two e u E L p hIncomingAt
  obtain ⟨hEOne,hMatched⟩ := four_incoming_matched e u E L p hIncomingAt hFour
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
  have hSelectedPrefix : MirroredSelectedPrefix u L (q+1) selected :=
    ⟨hNextLe,hSelectedL,hExit,hFuturePrefix⟩
  obtain ⟨hSameSelected,pairedN,hStrongStop⟩ :=
    mirrored_paired_first_non_nine_from_prefix e u E L (q+1) q selected
      he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame (Nat.le_refl (q+1))
      hNextLe hSelectedPrefix
  have hStop : BelowAncestorPairedStop e u E L q selected pairedN :=
    same_stop_below_ancestor e u E L q selected pairedN hStrongStop
  have hStopLe : q+2*pairedN+1≤selected := hStop.2.1
  have hReturnedRank : selected-(q+2*pairedN+1)<selected-p :=
    returned_stop_distance p selected pairedN hStopLe
  have hReturn : FourReturnCorridor e u E L p selected :=
    ⟨hEOne,hMatched,hQStrict,hQE,
      successor_distance_decreases p selected hStrict,hInlet,hFrame,
      pairedN,hStop,hReturnedRank⟩
  have hBridge : OddSevenFourBridge e u E L k selected :=
    ⟨hPLe,hPE,successor_distance_decreases k selected hBefore,
      hPoint,hNoTwo,Or.inl ⟨hStrict,hNine,Or.inr hFour⟩,
      (fun _hBefore => hIncomingAt),(fun _hBefore _hFour => hReturn)⟩
  exact ⟨hBridge,hReturn,pairedN,hSameSelected,hStrongStop,hStop,hReturnedRank⟩

theorem selected_base_one_paired_frontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hCurrent0 : 0<currentStop) (hCurrentE : currentStop<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOrigin : origin<currentStop)
    (hLe : currentStop≤selected) (hSelectedRoom : selected<L)
    (hFrame : Frame e u E L currentStop 1)
    (hCases : u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8)
    (hEqual : currentStop=selected → u currentStop=8)
    (hPrefix : ∀ v, currentStop≤v → v<selected → MirroredThirdRow u L v=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    BaseOnePairedFrontier e u E L origin currentStop selected := by
  have hParent := selected_base_one_stop_frontier e u E L origin currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
    hOrigin hLe hSelectedRoom hFrame hCases hEqual hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirst hSecond hFour hFirstSeven hSecondSeven hLaterStrict hLaterFour
  have hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected :=
    (hParent.2 hFirst hFour).1
  have hLTwo : 2≤L := width_at_least_two E L currentStop hEL hCurrent0 hCurrentE
  have hTTwo : carry (nextColumns u L) 2=1 :=
    prefix_one_seven_t_carry_two u L hu hLTwo hU0 hFirst hSecond
  let j := currentStop+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hFollowing : OddSevenFollowing e u E L currentStop selected := hAdvanced.2.1 hFirstSeven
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
    exact hPrefix n (Nat.le_trans (after_two_cursor currentStop) hLower) hUpper
  obtain ⟨hBridge,hReturn,pairedN,hSamePrefix,hStrongStop,hStop,_hSupplierRank⟩ :=
    paired_four_return_from_prefix e u E L k selected
      he hu hEL heg heu hU0 hT0 hR0 hEThree hLowAt
      hNextUL hNextUB hNextTL hNextTB hNextRL hNextRB
      hKStrict hSelectedRoom hTailPrefix hExitAt hFirst hTTwo hLaterStrict hLaterFour
  have hBridgeAt : OddSevenFourBridge e u E L (currentStop+2) selected := hBridge
  have hReturnAt : FourReturnCorridor e u E L (currentStop+3) selected := hReturn
  have hPrefixAt : MirroredSelectedPrefix u L (currentStop+5) selected := hSamePrefix
  have hStrongAt : MirroredPairedStop e u E L (currentStop+4) selected pairedN := hStrongStop
  have hStopAt : BelowAncestorPairedStop e u E L (currentStop+4) selected pairedN := hStop
  have hStopLe : currentStop+4+2*pairedN+1≤selected := hStopAt.2.1
  obtain ⟨hCurrentRank,hOriginRank⟩ :=
    stop_rank_below_origin origin currentStop selected pairedN hOrigin hStopLe
  refine ⟨⟨hBridgeAt,hReturnAt,pairedN,hStopAt,hCurrentRank,hOriginRank⟩,
    pairedN,hPrefixAt,hStrongAt,hStopAt,hCurrentRank,hOriginRank,?_⟩
  intro hEndpoint
  rw [hEndpoint]
  exact hStopAt.2.2.1

end P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier
