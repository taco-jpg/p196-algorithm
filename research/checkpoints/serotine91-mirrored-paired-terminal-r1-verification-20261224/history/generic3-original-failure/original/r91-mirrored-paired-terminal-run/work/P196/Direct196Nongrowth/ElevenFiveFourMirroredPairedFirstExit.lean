import P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn

/-! A finite U-layer paired first exit at the SAME selected Q exit.
The rank is the distance to that selected exit. No A-base descent or
global orbit realization is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirroredThirdRow (u : Nat → Nat) (L : Nat) : Nat → Nat :=
  nextColumns (nextColumns (nextColumns u L) L) L

def MirroredNinePoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧
  carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧
  carry R (L-(j+1))=1 ∧
  carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0

def MirroredPairFrame (e u : Nat → Nat) (E L k : Nat) : Prop :=
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) ∧
  carry u (k+1)=0 ∧ carry u (L-(k+1))=1 ∧
  carry (nextColumns u L) (k+1)=1 ∧
  carry (nextColumns u L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns u L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(k+1))=1

def MirroredPairProfile (e u : Nat → Nat) (E L k : Nat) : Prop :=
    let p := k+1
    let q := p+1
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1))) ∧
    (    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry e (E-(q-1))≤1 ∧ carry e (E-q)≤1 ∧
    carry e (E-(q+1))≤1 ∧ carry e (q+1)≤1 ∧
    u q+carry e (E-(q-1))=output e q+1+carry e (E-q) ∧
    e q+carry e (E-q)=8+10*carry e (q+1) ∧
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)))

def MirroredSelectedExit (u : Nat → Nat) (L start selected : Nat) : Prop :=
  let Q := MirroredThirdRow u L
  let S := nextColumns Q L
  let Z := nextColumns S (L+1)
  start≤selected ∧ selected<L ∧
  (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
  Q (selected-1)=9 ∧ carry Q selected=0 ∧
  carry Q (L-(selected-1))=1 ∧
  carry S selected=1 ∧ carry S (L+1-selected)=0 ∧
  carry Z selected=1 ∧ carry Z (L+1-selected)=0 ∧
  (∀ j, start≤j → j<selected → Q j=9)

def MirroredPairRecord (e u : Nat → Nat) (E L selected k : Nat) : Prop :=
  MirroredPairFrame e u E L k ∧ k+2<E ∧ k+2<selected ∧
  MirroredPairProfile e u E L k

def MirroredPairedStop
    (e u : Nat → Nat) (E L k selected n : Nat) : Prop :=
  let previous := k+2*n
  let stop := previous+1
  MirroredPairFrame e u E L previous ∧
  stop≤selected ∧ stop+1<E ∧ u stop≠9 ∧
  (∀ r, r<n → MirroredPairRecord e u E L selected (k+2*r)) ∧
  (∀ j, k<j → j<stop → MirroredNinePoint u L j) ∧
  ((stop<selected ∧ MirroredThirdRow u L stop=9) ∨
    (stop=selected ∧
      (MirroredThirdRow u L stop=10 ∨
       MirroredThirdRow u L stop=11 ∨ MirroredThirdRow u L stop=14)))

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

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

theorem mirrored_pair_frontier_room
    (u : Nat → Nat) (E L p : Nat)
    (hu : Admissible L u) (hLE : L=E+1)
    (hp : p<L) (hU0 : carry u L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hTTwo : carry (nextColumns u L) 2=1) :
    p+1<E := by
  have hEnd : p≠E := by
    intro hEqual
    subst p
    have hBack := back_equation u L E hu hp
    have hOne : L-E=1 := by omega
    have hZero : L-(E+1)=0 := by omega
    rw [hOne,hZero] at hBack
    change carry u 1=(u E+0)/10 at hBack
    simp only [Nat.add_zero] at hBack
    have hForward : carry u (E+1)=(u E+carry u E)/10 := rfl
    rw [hUL] at hForward
    simp only [Nat.add_zero] at hForward
    have hBackOne : carry u 1=1 := by
      simpa only [hOne] using hUB
    have hForwardZero : carry u (E+1)=0 := by
      simpa only [hLE] using hU0
    have hQuotientOne : u E/10=1 := hBack.symm.trans hBackOne
    have hQuotientZero : u E/10=0 := hForward.symm.trans hForwardZero
    omega
  have hPenultimate : p+1≠E := by
    intro hEqual
    have hIndex : L-p=2 := by omega
    have hZero : carry (nextColumns u L) 2=0 := by
      simpa only [hIndex] using hTB
    rw [hTTwo] at hZero
    exact Nat.one_ne_zero hZero
  omega

theorem mirrored_paired_first_non_nine
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hFrame : MirroredPairFrame e u E L k)
    (hStart : start≤k+1) (hBefore : k+1≤selected)
    (hSelected : MirroredSelectedExit u L start selected) :
    MirroredSelectedExit u L start selected ∧
    ∃ n, MirroredPairedStop e u E L k selected n := by
  have hInside : selected<L := hSelected.2.1
  have hExitCases :
      MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨
      MirroredThirdRow u L selected=14 := hSelected.2.2.1
  have hExitNotNine : MirroredThirdRow u L selected≠9 :=
    exit_not_nine (MirroredThirdRow u L selected) hExitCases
  have hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9 :=
    hSelected.2.2.2.2.2.2.2.2.2.2
  have hgo : ∀ d b, selected-(b+1)=d →
      MirroredPairFrame e u E L b → b+1≤selected → start≤b+1 →
      ∃ n, MirroredPairedStop e u E L b selected n := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro b hSize hAt hCursor hFrom
      have hp : b+1<L := Nat.lt_of_le_of_lt hCursor hInside
      have hAtCopy := hAt
      obtain ⟨hEPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hAtCopy
      have hRoom : b+2<E := mirrored_pair_frontier_room
        u E L (b+1) hu hLE hp hU0 hUL hUB hTB hTTwo
      by_cases hUNine : u (b+1)=9
      · have hPair : MirroredPairProfile e u E L b :=
          ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
            e u E L b he hu hLE heg heu hRoom hEPrevious hELow
            hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine
        obtain ⟨hFirst,hSecond,hNextFrame⟩ := pair_supplies_next_frame e u E L b hPair
        have hFirstQ : MirroredThirdRow u L (b+1)=9 := hFirst.2.2.2.1
        have hSecondQ : MirroredThirdRow u L (b+2)=9 := hSecond.2.2.2.1
        have hNextBefore : b+3≤selected :=
          two_nine_columns_before_selected (MirroredThirdRow u L)
            (b+1) selected hCursor hExitNotNine hFirstQ hSecondQ
        have hDrop : selected-((b+2)+1)<d :=
          rank_drops_two selected b d hSize hNextBefore
        obtain ⟨n,hRest⟩ :=
          ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame
            hNextBefore (advance_start start b hFrom)
        obtain ⟨hFinalFrame,hFinalBefore,hFinalRoom,hFinalNonNine,
          hEarlierPairs,hEarlierPoints,hFinalPosition⟩ := hRest
        refine ⟨n+1,?_⟩
        unfold MirroredPairedStop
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
          b+1≤selected ∧ b+2<E ∧ u (b+1)≠9 ∧
          (∀ r, r<0 → MirroredPairRecord e u E L selected (b+2*r)) ∧
          (∀ j, b<j → j<b+1 → MirroredNinePoint u L j) ∧
          ((b+1<selected ∧ MirroredThirdRow u L (b+1)=9) ∨
            (b+1=selected ∧
              (MirroredThirdRow u L (b+1)=10 ∨
               MirroredThirdRow u L (b+1)=11 ∨
               MirroredThirdRow u L (b+1)=14)))
        refine ⟨hAt,hCursor,hRoom,hUNine,?_,?_,?_⟩
        · intro r hr
          exact False.elim ((Nat.not_lt_zero r) hr)
        · intro j hLower hUpper
          exact False.elim (empty_initial_interval b j hLower hUpper)
        · by_cases hEqual : b+1=selected
          · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExitCases⟩
          · have hStrict : b+1<selected := strictly_before (b+1) selected hCursor hEqual
            exact Or.inl ⟨hStrict,hPrefix (b+1) hFrom hStrict⟩
  exact ⟨hSelected,hgo (selected-(k+1)) k rfl hFrame hBefore hStart⟩

#print axioms mirrored_pair_frontier_room
#print axioms mirrored_paired_first_non_nine

end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
