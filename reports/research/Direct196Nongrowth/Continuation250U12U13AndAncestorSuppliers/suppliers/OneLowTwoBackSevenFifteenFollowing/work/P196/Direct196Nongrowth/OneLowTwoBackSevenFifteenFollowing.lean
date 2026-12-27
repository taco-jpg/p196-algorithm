import P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
import P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
import P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing

/-! Existing110/101 continuation after the SAME strict U15 point.
The historical selected certificate is weakened only to its actually used data.
Whole previous outcomes and all selected equality alternatives remain. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
open P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SevenFifteenFollowingProfile
    (e u : Nat → Nat) (E L start s selected : Nat) : Prop :=
  let q := s+1
  let Q := MirroredThirdRow u L
  selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
  (∀ j, start≤j → j<selected → Q j=9) ∧
  q<E ∧ q+1<E ∧ q≤selected ∧ selected-q<selected-s ∧
  MirroredFourteenFollowingProfile e u E L s ∧ u q≠12 ∧
  ((q<selected ∧ (u q=11 ∨ u q=14)) ∨ (q=selected ∧ u q=13))

def SevenFifteenFollowingSelectedProgress
    (e u : Nat → Nat) (E L start i selected : Nat) : Prop :=
  SevenNineTenSelectedProgress e u E L start i selected ∧
  (i+3<selected → u (i+2)=7 → u (i+5)=10 → i+6<selected →
    SevenStrictFifteenProfile e u E L (i+6) selected ∧
    (carry (nextColumns u L) 2=1 →
      SevenFifteenFollowingProfile e u E L start (i+6) selected) ∧
    (u 1=7 → SevenFifteenFollowingProfile e u E L start (i+6) selected))


private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem selected_nine_strict (Q : Nat → Nat) (r selected : Nat)
    (hBefore : r≤selected)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hNine : Q r=9) : r<selected := by
  by_cases hSame : r=selected
  · rw [hSame] at hNine
    rcases hExit with hTen | hEleven | hFourteen <;> omega
  · omega

private theorem selected_prefix_cover (Q : Nat → Nat) (start i selected : Nat)
    (hStart : start≤i) (hBefore : i≤selected)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → Q j=9) :
    Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14 := by
  by_cases hEq : i=selected
  · rw [hEq]
    exact Or.inr hExit
  · have hStrict : i<selected := by omega
    exact Or.inl (hPrefix i hStart hStrict)

private theorem zero_not_cover (q : Nat) (hZero : q=0)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : False := by
  rcases hCover with h9 | h10 | h11 | h14 <;> omega

private theorem matched_six_upper (value digit beta inner : Nat)
    (hDigit : digit≤9) (hInner : inner≤1)
    (hGrowth : value+10*beta=digit+(6+9*beta)+inner) :
    value≤16 := by
  omega

private theorem one_low_twelve_fields
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : MirroredOneLowRows x t r q eta theta phi ul tl rl)
    (hTwelve : x=12) :
    q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1 := by
  rcases hRows with h11 | h12 | h13a | h13b | h13c | h14
  · exact False.elim ((by decide : (12 : Nat)≠11)
      (hTwelve.symm.trans h11.1))
  · obtain ⟨_hX,_hT,_hR,hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩ := h12
    exact ⟨hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩
  · exact False.elim ((by decide : (12 : Nat)≠13)
      (hTwelve.symm.trans h13a.1))
  · exact False.elim ((by decide : (12 : Nat)≠13)
      (hTwelve.symm.trans h13b.1))
  · exact False.elim ((by decide : (12 : Nat)≠13)
      (hTwelve.symm.trans h13c.1))
  · exact False.elim ((by decide : (12 : Nat)≠14)
      (hTwelve.symm.trans h14.1))

private theorem one_low_incoming_twelve
    (e u : Nat → Nat) (E q : Nat)
    (hIncoming : MirroredOneLowIncoming e u E q) (hTwelve : u q=12) :
    e q=6+9*carry e (E-q) := by
  rcases hIncoming with h11 | h12 | h13 | h14
  · exact False.elim ((by decide : (12 : Nat)≠11) (hTwelve.symm.trans h11.1))
  · exact h12.2.1
  · exact False.elim ((by decide : (12 : Nat)≠13) (hTwelve.symm.trans h13.1))
  · exact False.elim ((by decide : (12 : Nat)≠14) (hTwelve.symm.trans h14.1))

private theorem nine_not_exit (q : Nat) (hNine : q=9)
    (hExit : q=10 ∨ q=11 ∨ q=14) : False := by
  rcases hExit with h10 | h11 | h14 <;> omega

private theorem one_low_positions
    (x t r q eta theta phi ul tl rl : Nat)
    (hRows : MirroredOneLowRows x t r q eta theta phi ul tl rl)
    (hNotTwelve : x≠12) :
    (q=9 → x=11 ∨ x=14) ∧
    ((q=10 ∨ q=11 ∨ q=14) → x=13) := by
  constructor
  · intro hNine
    rcases hRows with h11 | h12 | h13a | h13b | h13c | h14
    · exact Or.inl h11.1
    · exact False.elim (hNotTwelve h12.1)
    · exact False.elim ((by decide : (9 : Nat)≠10)
        (hNine.symm.trans h13a.2.2.2.1))
    · exact False.elim ((by decide : (9 : Nat)≠11)
        (hNine.symm.trans h13b.2.2.2.1))
    · exact False.elim ((by decide : (9 : Nat)≠14)
        (hNine.symm.trans h13c.2.2.2.1))
    · exact Or.inr h14.1
  · intro hExit
    rcases hRows with h11 | h12 | h13a | h13b | h13c | h14
    · exact False.elim (nine_not_exit q h11.2.2.2.1 hExit)
    · exact False.elim (nine_not_exit q h12.2.2.2.1 hExit)
    · exact h13a.1
    · exact h13b.1
    · exact h13c.1
    · exact False.elim (nine_not_exit q h14.2.2.2.1 hExit)

private theorem before_from_room (E s : Nat) (hRoom : s+2<E) : s+1<E := by omega

private theorem strict_of_le_not_equal (x y : Nat)
    (hLe : x≤y) (hNe : x≠y) : x<y := by omega

private theorem rank_after_one (s selected : Nat)
    (hStrict : s<selected) : selected-(s+1)<selected-s := by omega

private theorem nested_five (i : Nat) : ((i+3)+1)+1=i+5 := by omega

private theorem nested_six (i : Nat) : (((i+3)+1)+1)+1=i+6 := by omega

private theorem five_equality_excludes_six_before (i selected : Nat)
    (hEqual : ((i+3)+1)+1=selected) (hStrict : i+6<selected) : False := by omega

private theorem six_equality_excludes_six_before (i selected : Nat)
    (hEqual : (((i+3)+1)+1)+1=selected) (hStrict : i+6<selected) : False := by omega

private theorem start_after_six (start i : Nat)
    (hStart : start≤i) : start≤i+6 := by omega


theorem physical_one_low_twelve_impossible
    (e u : Nat → Nat) (E L start q selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : q+1<E)
    (hRows : MirroredOneLowRows (u q) (nextColumns u L q)
      (nextColumns (nextColumns u L) L q) (MirroredThirdRow u L q)
      (carry u (L-(q+1))) (carry (nextColumns u L) (L-(q+1)))
      (carry (nextColumns (nextColumns u L) L) (L-(q+1)))
      (carry u (q+1)) (carry (nextColumns u L) (q+1))
      (carry (nextColumns (nextColumns u L) L) (q+1)))
    (hIncoming : MirroredOneLowIncoming e u E q)
    (hStart : start≤q) (hBefore : q≤selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)
    (hTwelve : u q=12) : False := by
  let r := q+1
  have hrE : r<E := hRoom
  have hrL : r<L := by
    rw [hEL]
    exact Nat.lt_trans hrE (Nat.lt_succ_self E)
  obtain ⟨hQq,hUB,hTB,hRB,hUL,hTL,hRL⟩ := one_low_twelve_fields
    (u q) (nextColumns u L q) (nextColumns (nextColumns u L) L q)
    (MirroredThirdRow u L q) (carry u (L-r))
    (carry (nextColumns u L) (L-r)) (carry (nextColumns (nextColumns u L) L) (L-r))
    (carry u r) (carry (nextColumns u L) r)
    (carry (nextColumns (nextColumns u L) L) r) hRows hTwelve
  have hEQ := one_low_incoming_twelve e u E q hIncoming hTwelve
  have hGrowth := growth_identity e E r he heg (Nat.zero_lt_succ q) hrE
  have hIndex : r-1=q := Nat.add_sub_cancel q 1
  rw [hIndex,heu r hrL,hEQ] at hGrowth
  have hEInner : carry e (E-r)≤1 :=
    carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le _ _)
  have hUpper := matched_six_upper (u r) (output e r)
    (carry e (E-q)) (carry e (E-r)) (output_bounded e r) hEInner hGrowth
  have hFollowing :=
    ElevenFiveFourSeventeenNineFollowing.actual_low_one_zero_one_back_one_following
      u L r hu hrL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  have hZero : MirroredThirdRow u L r=0 := hFollowing.2.1
  have hStrict := selected_nine_strict (MirroredThirdRow u L) q selected
    hBefore hExit hQq
  have hRBefore : r≤selected := Nat.succ_le_of_lt hStrict
  have hCover := selected_prefix_cover (MirroredThirdRow u L) start r selected
    (Nat.le_trans hStart (Nat.le_succ q)) hRBefore hExit
    hPrefix
  exact zero_not_cover (MirroredThirdRow u L r) hZero hCover


theorem physical_seven_fifteen_following
    (e u : Nat → Nat) (E L start s selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hStart : start≤s) (hStrict : s<selected) (hSelectedL : selected<L)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)
    (hPoint : SevenStrictFifteenProfile e u E L s selected)
    (hTTwo : carry (nextColumns u L) 2=1) :
    SevenStrictFifteenProfile e u E L s selected ∧
    SevenFifteenFollowingProfile e u E L start s selected := by
  let q := s+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := MirroredThirdRow u L
  have hPointCopy := hPoint
  obtain ⟨_hsE,_hU15,_hT12,_hR4,_hQ9,
    hUB,hTB,hRB,hUL,hTL,hRL,hEPrevious,hELow,_hAliases,
    hQLe,_hHistoricalBoundary,_hFirstRoom,hSecondRoom,_hOriginal⟩ := hPointCopy
  have hRoom : s+2<E := hSecondRoom hTTwo
  have hQE : q<E := before_from_room E s hRoom
  have hQNextE : q+1<E := hRoom
  have hQStart : start≤q := Nat.le_trans hStart (Nat.le_succ s)
  have hCover := selected_prefix_cover Q start q selected hQStart hQLe hExit hPrefix
  have hFull := OneLowTwoBackFourteenPhysicalCore.physical_mirrored_fourteen_e_only_rows
    e u E L s he hu hEL heg heu hU0 hT0 hR0 hRoom hEPrevious hELow
    hUL hUB hTL hTB hRL hRB hCover
  have hRows := hFull.2.2.2.1
  have hIncoming := hFull.2.2.2.2
  have hNotTwelve : u q≠12 := by
    intro hTwelve
    exact physical_one_low_twelve_impossible e u E L start q selected he hu hEL heg heu
      hU0 hT0 hR0 hQNextE hRows hIncoming hQStart hQLe hExit hPrefix hTwelve
  have hPositions := one_low_positions (u q) (T q) (R q) (Q q)
    (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))
    (carry u (q+1)) (carry T (q+1)) (carry R (q+1)) hRows hNotTwelve
  have hPosition :
      (q<selected ∧ (u q=11 ∨ u q=14)) ∨ (q=selected ∧ u q=13) := by
    by_cases hEqual : q=selected
    · have hAt : Q q=10 ∨ Q q=11 ∨ Q q=14 := by
        simpa only [hEqual] using hExit
      exact Or.inr ⟨hEqual,hPositions.2 hAt⟩
    · have hBefore := strict_of_le_not_equal q selected hQLe hEqual
      have hNine := hPrefix q hQStart hBefore
      exact Or.inl ⟨hBefore,hPositions.1 hNine⟩
  exact ⟨hPoint,hSelectedL,hExit,hPrefix,hQE,hQNextE,hQLe,
    rank_after_one s selected hStrict,hFull,hNotTwelve,hPosition⟩


theorem selected_eight_three_seven_fifteen_following





    (e u : Nat → Nat) (E L start i selected : Nat)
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
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    SevenFifteenFollowingSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_nine_ten_links e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hkBefore hSeven hTen hsBefore
  have hLinks := (hParent.2 hkBefore hSeven).2
  obtain ⟨_hmE,_hmLe,_hRank,_hLower,_hUpper,_hRows,_hPosition,hGuards,_hNine,hTenLink⟩ := hLinks
  have hTenAt : u (((i+3)+1)+1)=10 := by
    rw [nested_five i]
    exact hTen
  obtain ⟨_hEM,_hMLow,_hMAliases,hCases⟩ := hTenLink hTenAt
  rcases hCases with ⟨hMEqual,_hQTen⟩ |
    ⟨_hmStrict,_hTenPoint,_hsE,_hsLe,_hNextRank,hNextCases⟩
  · exact False.elim (five_equality_excludes_six_before i selected hMEqual hsBefore)
  · rcases hNextCases with ⟨hSEqual,_hExitAt⟩ | ⟨_hsStrict,hPoint⟩
    · exact False.elim (six_equality_excludes_six_before i selected hSEqual hsBefore)
    · have hPointAt : SevenStrictFifteenProfile e u E L (i+6) selected := by
        have hRaw : SevenStrictFifteenProfile e u E L ((((i+3)+1)+1)+1) selected := hPoint
        simpa only [nested_six i] using hRaw
      have hStartAt := start_after_six start i hStart
      have hFollowing : carry (nextColumns u L) 2=1 →
          SevenFifteenFollowingProfile e u E L start (i+6) selected := by
        intro hTTwo
        exact (physical_seven_fifteen_following e u E L start (i+6) selected he hu hEL heg heu
          hU0 hT0 hR0 hStartAt hsBefore hSelectedL hExit hPrefix hPointAt hTTwo).2
      have hOriginal : u 1=7 → SevenFifteenFollowingProfile e u E L start (i+6) selected := by
        intro hSecond
        exact hFollowing (hGuards hSecond).2
      exact ⟨hPointAt,hFollowing,hOriginal⟩



end P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
