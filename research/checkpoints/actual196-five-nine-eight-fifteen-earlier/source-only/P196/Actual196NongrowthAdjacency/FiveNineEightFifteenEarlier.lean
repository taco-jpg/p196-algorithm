import P196.Actual196FourteenSourceEighteenZeroReturn
import P196.Actual196TwoFourteenPZeroAOneElevenNine

/-! SAME actual predecessor for the remaining [5,9,8,15] terminal case.
Source-only; original growing balance and source-nine split are reused. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAOne
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem growing_fourth_bound
    (w : Nat) (s : List Nat) (history : OverflowTail [9,8,w] s 14 1 1) :
    w≤14 := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons history
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 4 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 4 4 p B q r
    (by decide) (by decide) hp hB hq hr hy1 hv1 hy2
  rw [hAlow,hBlow,hBeq] at hv2
  have high : (4+9*q+r)%10≤5 := by
    have qCases : q=0 ∨ q=1 := by omega
    have rCases : r=0 ∨ r=1 := by omega
    rcases qCases with rfl | rfl <;> rcases rCases with rfl | rfl <;> decide
  have low := Nat.mod_lt (C+q) (by decide : 0<10)
  change w=(C+q)%10+(4+9*q+r)%10 at hv2
  omega

theorem forward_mode_zero
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (hK : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[5,9,8,15]) :
    DecimalDigits.carry q K=0 := by
  apply short_forward_nongrowing 5 [9,8,15] (by decide) (by decide)
    ?_ q K ad (by simpa using hK) word
  intro s history
  have bound := growing_fourth_bound 15 s history
  omega

theorem nongrowing_sources
    (s : List Nat) (history : NoOverflow [5,9,8,15] s 0 0) :
    s=[2,9,14,7] ∨ s=[2,14,13,17] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons history
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A=2 := by simpa using hAeq
  have hp1 : p=1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_lower_zero_upper_one_cases B q hB hq hy1 hv1 with
    ⟨h1,hq1,hlow1⟩ | ⟨h1,hq1,hlow1⟩
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hport2,hlow2⟩ := nongrowing_inverse_unique 8 C 0 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C=14 := by simpa using hCeq
    have hr0 : r=0 := by simpa using hport2
    rw [hlow2,hr0] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,_hport3,_hlow3⟩ := nongrowing_inverse_unique 15 D 1 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 hv3
    have h3 : D=7 := by simpa using hDeq
    cases tail3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hport2,hlow2⟩ := nongrowing_inverse_unique 8 C 1 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C=13 := by simpa using hCeq
    have hr1 : r=1 := by simpa using hport2
    rw [hlow2,hr1] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,_hport3,_hlow3⟩ := nongrowing_inverse_unique 15 D 1 1 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 hv3
    have h3 : D=17 := by simpa using hDeq
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def EarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum d L) 4=[5,9,8,15] ∧
    NoOverflow [5,9,8,15] (wordPrefix (columnSum e K) 4) 0 0 ∧
    (wordPrefix (columnSum e K) 4=[2,9,14,7] ∨
      wordPrefix (columnSum e K) 4=[2,14,13,17])

theorem actual_five_nine_eight_fifteen_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[5,9,8,15]) :
    EarlierHistory t L d := by
  obtain ⟨e,K,eCan,join,width,map,mode,relation⟩ :=
    actual_nongrowing_four_relation t L 5 9 8 15 d hL can word forward_mode_zero
  exact ⟨e,K,eCan,join,width,map,mode,word,relation,
    nongrowing_sources (wordPrefix (columnSum e K) 4) relation⟩

#print axioms growing_fourth_bound
#print axioms forward_mode_zero
#print axioms nongrowing_sources
#print axioms actual_five_nine_eight_fifteen_earlier_history
end P196.Actual196NongrowthAdjacency.FiveNineEightFifteenEarlier
