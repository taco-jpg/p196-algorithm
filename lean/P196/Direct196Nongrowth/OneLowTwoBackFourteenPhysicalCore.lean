import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit

/-! Exact physical23 projection of source-only2999. The unrelated paired20
endpoint is not part of this module. All proof and proposition bodies below
are literal source declarations, under a new namespace. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def MirroredOneLowIncoming (e u : Nat → Nat) (E q : Nat) : Prop :=
  (u q=11 ∧ e q=5+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=5 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=14 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
  (u q=12 ∧ e q=6+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=6 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=15 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
  (u q=13 ∧ e q=7+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=7 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=16 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
  (u q=14 ∧ e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)))

def MirroredFourteenFollowingProfile
    (e u : Nat → Nat) (E L p : Nat) : Prop :=
  let q := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e p=6+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧
  ((e p=6 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨
    (e p=15 ∧ carry e (E-p)=1 ∧ carry e q=1)) ∧
  MirroredOneLowRows (u q) (T q) (R q) (Q q)
    (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1)))
    (carry u (q+1)) (carry T (q+1)) (carry R (q+1)) ∧
  MirroredOneLowIncoming e u E q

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

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem matched_aliases (x back low base : Nat)
    (hBack : back≤1) (hValue : x=base+9*back) (hLow : low=back) :
    (x=base ∧ back=0 ∧ low=0) ∨
    (x=base+9 ∧ back=1 ∧ low=1) := by
  by_cases hZero : back=0
  · exact Or.inl ⟨by omega,hZero,by omega⟩
  · have hOne : back=1 := by omega
    exact Or.inr ⟨by omega,hOne,by omega⟩

private theorem fourteen_index_rooms (E L p : Nat)
    (hEL : L=E+1) (hRoom : p+2<E) :
    p<E ∧ p<L ∧ p+1<E ∧ p+1<L ∧ (p+1)+1<E ∧ (p+1)+1<L := by
  omega

theorem physical_mirrored_fourteen_e_only_rows
    (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEP : e p=6+9*carry e (E-p))
    (hELQ : carry e (p+1)=carry e (E-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hQCover : MirroredThirdRow u L (p+1)=9 ∨
      MirroredThirdRow u L (p+1)=10 ∨ MirroredThirdRow u L (p+1)=11 ∨
      MirroredThirdRow u L (p+1)=14) :
    MirroredFourteenFollowingProfile e u E L p := by
  let q := p+1
  obtain ⟨_hpE,_hpL,hqE,hqL,_hrE,_hrL⟩ := fourteen_index_rooms E L p hEL hRoom
  have hPoint := ElevenFiveFourMirroredOneLowTerminalRows.actual_reflected_mirrored_one_low_rows
    u L q hu hqL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
  have hEPBound : carry e (E-p)≤1 :=
    carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le _ _)
  have hPreviousAliases := matched_aliases (e p) (carry e (E-p))
    (carry e q) 6 hEPBound hEP hELQ
  have hRows := hPoint.2 hQCover
  refine ⟨hEP,hELQ,hPreviousAliases,hRows,?_⟩
  have hPreviousIndex : q-1=p := Nat.add_sub_cancel p 1
  have hPreviousAt : e (q-1)=6+9*carry e (E-(q-1)) := by
    rw [hPreviousIndex]
    exact hEP
  have hLowAt : carry e q=carry e (E-(q-1)) := by
    rw [hPreviousIndex]
    exact hELQ
  have hBackBound : carry e (E-q)≤1 :=
    carry_bounded e E he.2.2.1 (E-q) (Nat.sub_le _ _)
  rcases hPoint.1 with h11 | h12 | h13 | h14
  · have hAt := matched_e_step e E q 6 5 he (Nat.zero_lt_succ p)
      hqE heg (by decide) (by decide) hPreviousAt hLowAt
      ((heu q hqL).trans h11)
    have hAliases := matched_aliases (e q) (carry e (E-q))
      (carry e (q+1)) 5 hBackBound hAt.1 hAt.2
    exact Or.inl ⟨h11,hAt.1,hAt.2,hAliases⟩
  · have hAt := matched_e_step e E q 6 6 he (Nat.zero_lt_succ p)
      hqE heg (by decide) (by decide) hPreviousAt hLowAt
      ((heu q hqL).trans h12)
    have hAliases := matched_aliases (e q) (carry e (E-q))
      (carry e (q+1)) 6 hBackBound hAt.1 hAt.2
    exact Or.inr (Or.inl ⟨h12,hAt.1,hAt.2,hAliases⟩)
  · have hAt := matched_e_step e E q 6 7 he (Nat.zero_lt_succ p)
      hqE heg (by decide) (by decide) hPreviousAt hLowAt
      ((heu q hqL).trans h13)
    have hAliases := matched_aliases (e q) (carry e (E-q))
      (carry e (q+1)) 7 hBackBound hAt.1 hAt.2
    exact Or.inr (Or.inr (Or.inl ⟨h13,hAt.1,hAt.2,hAliases⟩))
  · have hAt := matched_e_step e E q 6 8 he (Nat.zero_lt_succ p)
      hqE heg (by decide) (by decide) hPreviousAt hLowAt
      ((heu q hqL).trans h14)
    have hAliases := matched_aliases (e q) (carry e (E-q))
      (carry e (q+1)) 8 hBackBound hAt.1 hAt.2
    exact Or.inr (Or.inr (Or.inr (⟨h14,hAt.1,hAt.2,hAliases⟩)))

end P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
