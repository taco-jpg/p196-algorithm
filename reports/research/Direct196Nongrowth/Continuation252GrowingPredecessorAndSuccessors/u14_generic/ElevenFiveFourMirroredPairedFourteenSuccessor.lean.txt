import P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance

/- Paired U14 successor using the existing physical core and SAME-selected U12 exclusion. The strict U14 arm returns to all nine with matched E1/E10 and smaller selected distance. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore

def FourteenReturnedNine (e u : Nat → Nat) (E L r : Nat) : Prop :=
  (
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u r=9 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
    carry u (L-(r+1))=0 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=1 ∧
    carry u (r+1)=1 ∧ carry T (r+1)=1 ∧ carry R (r+1)=0) ∧
  e r=1+9*carry e (E-r) ∧ carry e (r+1)=carry e (E-r) ∧
  ((e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨
   (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1))


def PairedFourteenSuccessorProfile
    (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  MirroredFourteenFollowingProfile e u E L p ∧ q≤selected ∧ u q≠12 ∧
  ((q<selected ∧ u q=11 ∧ T q=4 ∧ R q=9 ∧ Q q=9) ∨
   (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=10) ∨
   (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=11) ∨
   (q=selected ∧ u q=13 ∧ T q=8 ∧ R q=17 ∧ Q q=14) ∨
   (q<selected ∧ u q=14 ∧ T q=9 ∧ R q=9 ∧ Q q=9)) ∧
  (u q=14 →
    r<selected ∧ r+1<E ∧ selected-r<selected-p ∧
    FourteenReturnedNine e u E L r)

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he


private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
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


private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega


private theorem matched_balance
    (value back nextCarry beta d c : Nat)
    (hGrowth : (d+c)+10*(nextCarry+beta)=value+(d+9*beta)+beta+back) :
    value+back=c+10*nextCarry := by
  omega


private theorem matched_aliases
    (value back low c : Nat) (hBack : back≤1)
    (hValue : value=c+9*back) (hLow : low=back) :
    (value=c ∧ back=0 ∧ low=0) ∨
      (value=c+9 ∧ back=1 ∧ low=1) := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with hZero | hOne
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · exact Or.inr ⟨by omega,hOne,by omega⟩


private theorem physical_matched_incoming
    (e u : Nat → Nat) (E L i d c : Nat)
    (he : Admissible E e) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E) (hiL : i<L)
    (hPrevious : e (i-1)=d+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=d+c) (hC0 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  let beta := carry e (E-(i-1))
  let inner := carry e (E-(i+1))
  have hBeta : beta≤1 := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hInner : inner≤1 := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_equation e E i he hi0 hiE heg
  rw [heu i hiL,hValue,hPrevious,hLow] at hGrowth
  have hAt :
      (d+c)+10*(carry e (i+1)+beta)=
        e i+(d+9*beta)+beta+carry e (E-i) := hGrowth
  have hBalance := matched_balance (e i) (carry e (E-i)) (carry e (i+1))
    beta d c hAt
  have hBack := back_equation e E i he hiE
  have hNext : carry e (i+1)=(e i+beta)/10 := by
    change (e i+carry e i)/10=(e i+beta)/10
    rw [hLow]
  exact incoming_a_base (e i) beta inner (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hiE) hBeta hInner hC0 hC8 hBack hNext hBalance


private theorem thirteen_return_indices (E L p : Nat)
    (hEL : L=E+1) (hRoom : p+2<E) :
    p<E ∧ p<L ∧ p+1<E ∧ p+1<L ∧ (p+1)+1<E ∧ (p+1)+1<L := by
  omega


private theorem strict_successor_order (p selected : Nat)
    (hBefore : p<selected) : p+1≤selected := by
  omega


private theorem two_step_rank (selected p : Nat)
    (hBefore : (p+1)+1<selected) :
    selected-((p+1)+1)<selected-p := by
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


private theorem nine_not_exit (q : Nat) (hNine : q=9)
    (hExit : q=10 ∨ q=11 ∨ q=14) : False := by
  rcases hExit with h10 | h11 | h14 <;> omega


private theorem strict_of_le_not_equal (x y : Nat)
    (hLe : x≤y) (hNe : x≠y) : x<y := by omega


private theorem growth_lower_seven (x out previous oldBack nextBack : Nat)
    (hPair : (previous=8 ∧ oldBack=0) ∨ (previous=17 ∧ oldBack=1))
    (hGrowth : x+10*oldBack=out+previous+nextBack) : 7≤x := by
  rcases hPair with ⟨hPrevious,hOldBack⟩ | ⟨hPrevious,hOldBack⟩ <;> omega


private theorem lower_eight_from_seven (x y eta theta : Nat)
    (hLower : 7≤x) (hEta : eta≤1) (hTheta : theta≤1)
    (hBack : 0=(y+theta)/10)
    (hT : y=(x+1)%10+(x+eta)%10) : 8≤x := by
  by_cases hEight : 8≤x
  · exact hEight
  · have hSeven : x=7 := by omega
    have hMod : (7+eta)%10=7+eta := Nat.mod_eq_of_lt (by omega)
    rw [hSeven] at hT
    change y=8+(7+eta)%10 at hT
    rw [hMod] at hT
    have hDiv : (y+theta)/10=1 := by omega
    exact False.elim ((by decide : (0 : Nat)≠1) (hBack.trans hDiv))


private theorem nine_room
    (u : Nat → Nat) (E L r : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hrE : r<E) (hOne : u 1=7) (hNine : u r=9) :
    r+1<E := by
  have hrL : r<L := by omega
  have hNotBoundary : r+1≠E := by
    intro hBoundary
    have hIndex : L-1-r=1 := by omega
    have hMirror := hu.2.2.2.1 r hrL
    rw [hIndex,hOne] at hMirror
    exact (by decide : (9 : Nat)≠7) (hNine.symm.trans hMirror)
  omega


private theorem reflection_index (L i : Nat) :
    L-1-i=L-(i+1) := by
  omega


private theorem after_successor (p j : Nat) (h : p+1≤j) : p<j := by
  omega


private theorem fourteen_point_fields (u : Nat → Nat) (L q : Nat)
    (hRows : MirroredOneLowRows (u q) (nextColumns u L q)
      (nextColumns (nextColumns u L) L q) (MirroredThirdRow u L q)
      (carry u (L-(q+1))) (carry (nextColumns u L) (L-(q+1)))
      (carry (nextColumns (nextColumns u L) L) (L-(q+1)))
      (carry u (q+1)) (carry (nextColumns u L) (q+1))
      (carry (nextColumns (nextColumns u L) L) (q+1))) (hFourteen : u q=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=0 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=1 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0 := by
  rcases hRows with hEleven | hTwelve | hThirteenTen |
    hThirteenEleven | hThirteenFourteen | hRow
  · exact False.elim ((by decide : (14 : Nat)≠11) (hFourteen.symm.trans hEleven.1))
  · exact False.elim ((by decide : (14 : Nat)≠12) (hFourteen.symm.trans hTwelve.1))
  · exact False.elim ((by decide : (14 : Nat)≠13) (hFourteen.symm.trans hThirteenTen.1))
  · exact False.elim ((by decide : (14 : Nat)≠13) (hFourteen.symm.trans hThirteenEleven.1))
  · exact False.elim ((by decide : (14 : Nat)≠13) (hFourteen.symm.trans hThirteenFourteen.1))
  · exact hRow.2


private theorem incoming_fourteen_fields
    (e u : Nat → Nat) (E q : Nat)
    (hIncoming : MirroredOneLowIncoming e u E q) (hFourteen : u q=14) :
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)) := by
  rcases hIncoming with hEleven | hTwelve | hThirteen | hRow
  · exact False.elim ((by decide : (14 : Nat)≠11) (hFourteen.symm.trans hEleven.1))
  · exact False.elim ((by decide : (14 : Nat)≠12) (hFourteen.symm.trans hTwelve.1))
  · exact False.elim ((by decide : (14 : Nat)≠13) (hFourteen.symm.trans hThirteen.1))
  · exact hRow.2

private theorem selected_non_nine
    (Q : Nat → Nat) (q selected : Nat)
    (hOrder : q≤selected)
    (hRun : ∀ j, q≤j → j<selected → Q j=9)
    (hAt : Q q=10 ∨ Q q=11 ∨ Q q=14) : q=selected := by
  by_cases hEqual : q=selected
  · exact hEqual
  · have hBefore := strict_of_le_not_equal q selected hOrder hEqual
    exact False.elim (nine_not_exit (Q q) (hRun q (Nat.le_refl q) hBefore) hAt)

private theorem point_positions
    (u : Nat → Nat) (L q selected : Nat)
    (hRows : MirroredOneLowRows (u q) (nextColumns u L q)
      (nextColumns (nextColumns u L) L q) (MirroredThirdRow u L q)
      (carry u (L-(q+1))) (carry (nextColumns u L) (L-(q+1)))
      (carry (nextColumns (nextColumns u L) L) (L-(q+1)))
      (carry u (q+1)) (carry (nextColumns u L) (q+1))
      (carry (nextColumns (nextColumns u L) L) (q+1))) (hNotTwelve : u q≠12)
    (hOrder : q≤selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, q≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (q<selected ∧ u q=11 ∧ T q=4 ∧ R q=9 ∧ Q q=9) ∨
    (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=10) ∨
    (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=11) ∨
    (q=selected ∧ u q=13 ∧ T q=8 ∧ R q=17 ∧ Q q=14) ∨
    (q<selected ∧ u q=14 ∧ T q=9 ∧ R q=9 ∧ Q q=9) := by
  let Q := nextColumns (nextColumns (nextColumns u L) L) L
  rcases hRows with
    ⟨hU,hT,hR,hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩ |
    ⟨hU,_hT,_hR,_hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩ |
    ⟨hU,hT,hR,hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩ |
    ⟨hU,hT,hR,hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩ |
    ⟨hU,hT,hR,hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩ |
    ⟨hU,hT,hR,hQ,_hUB,_hTB,_hRB,_hUL,_hTL,_hRL⟩
  · have hBefore := selected_nine_strict Q q selected hOrder hExit hQ
    exact Or.inl ⟨hBefore,hU,hT,hR,hQ⟩
  · exact False.elim (hNotTwelve hU)
  · have hAt := selected_non_nine Q q selected hOrder hRun (Or.inl hQ)
    exact Or.inr (Or.inl ⟨hAt,hU,hT,hR,hQ⟩)
  · have hAt := selected_non_nine Q q selected hOrder hRun (Or.inr (Or.inl hQ))
    exact Or.inr (Or.inr (Or.inl ⟨hAt,hU,hT,hR,hQ⟩))
  · have hAt := selected_non_nine Q q selected hOrder hRun (Or.inr (Or.inr hQ))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hAt,hU,hT,hR,hQ⟩)))
  · have hBefore := selected_nine_strict Q q selected hOrder hExit hQ
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hBefore,hU,hT,hR,hQ⟩)))

theorem physical_paired_fourteen_successor
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 0<p) (hRoom : p+2<E) (hOne : u 1=7)
    (hPrevious : e (p-1)=8+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hFourteen : u p=14)
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, p<j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    PairedFourteenSuccessorProfile e u E L p selected := by
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hpE,hpL,_hqE,_hqL,hrE,hrL⟩ := thirteen_return_indices E L p hEL hRoom
  have hr0 : 0<r := Nat.zero_lt_succ q
  have hrPrevious : r-1=q := Nat.add_sub_cancel q 1
  have hMatchedP := physical_matched_incoming e u E L p 8 6 he heg heu
    hp0 hpE hpL hPrevious hLow hFourteen (by decide) (by decide)
  have hQOrder : q≤selected := strict_successor_order p selected hBefore
  have hRunAt : ∀ j, q≤j → j<selected → Q j=9 := by
    intro j hj hBeforeJ
    exact hRun j (after_successor p j hj) hBeforeJ
  have hCover := selected_prefix_cover Q q q selected
    (Nat.le_refl q) hQOrder hExit hRunAt
  have hCore := OneLowTwoBackFourteenPhysicalCore.physical_mirrored_fourteen_e_only_rows
    e u E L p he hu hEL heg heu hU0 hT0 hR0 hRoom
    hMatchedP.1 hMatchedP.2 hUL hUB hTL hTB hRL hRB hCover
  have hRows :
      MirroredOneLowRows (u q) (nextColumns u L q)
      (nextColumns (nextColumns u L) L q) (MirroredThirdRow u L q)
      (carry u (L-(q+1))) (carry (nextColumns u L) (L-(q+1)))
      (carry (nextColumns (nextColumns u L) L) (L-(q+1)))
      (carry u (q+1)) (carry (nextColumns u L) (q+1))
      (carry (nextColumns (nextColumns u L) L) (q+1)) := hCore.2.2.2.1
  have hIncoming : MirroredOneLowIncoming e u E q := hCore.2.2.2.2
  have hNotTwelve : u q≠12 := by
    intro hTwelve
    exact OneLowTwoBackSevenFifteenFollowing.physical_one_low_twelve_impossible
      e u E L q q selected he hu hEL heg heu hU0 hT0 hR0 hRoom
      hRows hIncoming (Nat.le_refl q) hQOrder hExit hRunAt hTwelve
  have hPositions := point_positions u L q selected hRows hNotTwelve hQOrder hExit hRunAt
  have hFollowing : u q=14 →
      r<selected ∧ r+1<E ∧ selected-r<selected-p ∧
      FourteenReturnedNine e u E L r := by
    intro hQFourteen
    obtain ⟨_hTQ,_hRQ,hQQ,hUBR,hTBR,hRBR,hULR,hTLR,hRLR⟩ :=
      fourteen_point_fields u L q hRows hQFourteen
    have hQBefore : q<selected :=
      selected_nine_strict Q q selected hQOrder hExit hQQ
    have hROrder : r≤selected := strict_successor_order q selected hQBefore
    have hIncomingFourteen := incoming_fourteen_fields e u E q hIncoming hQFourteen
    have hQPair :
        (e q=8 ∧ carry e (E-q)=0) ∨
        (e q=17 ∧ carry e (E-q)=1) := by
      rcases hIncomingFourteen.2.2 with ⟨hE,hB,_hLow⟩ | ⟨hE,hB,_hLow⟩
      · exact Or.inl ⟨hE,hB⟩
      · exact Or.inr ⟨hE,hB⟩
    have hEGrowthR := growth_identity e E r he heg hr0 hrE
    rw [hrPrevious,heu r hrL] at hEGrowthR
    have hSeven := growth_lower_seven (u r) (output e r) (e q)
      (carry e (E-q)) (carry e (E-r)) hQPair hEGrowthR
    have hTWidth : nextWidth u L=L := by
      unfold nextWidth
      exact if_pos (show carry u L=0 from hU0)
    have hTAdmAt := NormalizationBridge.admissible_next u L hu
    rw [hTWidth] at hTAdmAt
    have hTAdm : Admissible L T := hTAdmAt
    let eta := carry u (L-(r+1))
    let theta := carry T (L-(r+1))
    have hEta : eta≤1 :=
      carry_bounded u L hu.2.2.1 (L-(r+1)) (Nat.sub_le _ _)
    have hTheta : theta≤1 :=
      carry_bounded T L hTAdm.2.2.1 (L-(r+1)) (Nat.sub_le _ _)
    have hTBackAt : carry T (L-r)=0 := hTBR
    have hTBackR : 0=(T r+theta)/10 := by
      have hBack := back_equation T L r hTAdm hrL
      rw [hTBackAt] at hBack
      exact hBack
    have hULAt : carry u r=1 := hULR
    have hTF := folded_emission_no_overflow u L r hrL hu.2.2.2.1 hU0
    rw [reflection_index L r] at hTF
    change T r=(u r+carry u r)%10+(u r+eta)%10 at hTF
    rw [hULAt] at hTF
    have hEight := lower_eight_from_seven (u r) (T r) eta theta
      hSeven hEta hTheta hTBackR hTF
    have hPointR := ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight
      u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hEight
    have hURNine : u r=9 := hPointR.1
    have hQRNine : Q r=9 := hPointR.2.2.2.1
    have hPreviousR : e (r-1)=8+9*carry e (E-(r-1)) := by
      rw [hrPrevious]
      exact hIncomingFourteen.1
    have hLowR : carry e r=carry e (E-(r-1)) := by
      rw [hrPrevious]
      exact hIncomingFourteen.2.1
    have hMatchedR := physical_matched_incoming e u E L r 8 1 he heg heu
      hr0 hrE hrL hPreviousR hLowR hURNine (by decide) (by decide)
    have hRCases :
        (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨
        (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1) :=
      matched_aliases (e r) (carry e (E-r)) (carry e (r+1)) 1
        (carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le _ _)) hMatchedR.1 hMatchedR.2
    have hRBefore : r<selected :=
      selected_nine_strict Q r selected hROrder hExit hQRNine
    have hRoomR : r+1<E := nine_room u E L r hu hEL hrE hOne hURNine
    have hRank : selected-r<selected-p := two_step_rank selected p hRBefore
    exact ⟨hRBefore,hRoomR,hRank,hPointR,hMatchedR.1,hMatchedR.2,hRCases⟩
  exact ⟨hCore,hQOrder,hNotTwelve,hPositions,hFollowing⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor.physical_paired_fourteen_successor

end P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor
