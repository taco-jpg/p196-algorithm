import P196.Actual196FirstGrowingFifteenTwoMapCoupling
import P196.Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
import P196.Actual196TenTwoFourCommonGrowingPredecessor

/-!
Attach the I15 two-growing-map restriction to a genuine actual predecessor
chain. The complete unique-incoming history and the SAME canonical J and q
witnesses are retained. Reflection and central parity derive width at least
fifteen for I, so no new width or age premise is added to the original branch.
-/
namespace Actual196FirstGrowingFifteenIncomingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fifteen_width_from_reflection
    (p : Nat → Nat) (L : Nat) (hL : 8≤L) (ha : Admissible L p)
    (hp : wordPrefix p 6=[1,3,6,8,13,17])
    (h6 : p 6=15) (h7 : p 7≤14) : 15≤L := by
  have h1 : p 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : p 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : p 3=8 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : p 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : p 5=17 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  by_cases hlarge : 15≤L
  · exact hlarge
  · have hcases : L=8 ∨ L=9 ∨ L=10 ∨ L=11 ∨ L=12 ∨ L=13 ∨ L=14 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs := ha.2.2.2.1 1 (by decide)
      change p 1=p 6 at hs
      rw [h1,h6] at hs
      omega
    · have hs := ha.2.2.2.1 2 (by decide)
      change p 2=p 6 at hs
      rw [h2,h6] at hs
      omega
    · have hs := ha.2.2.2.1 3 (by decide)
      change p 3=p 6 at hs
      rw [h3,h6] at hs
      omega
    · have hs := ha.2.2.2.1 4 (by decide)
      change p 4=p 6 at hs
      rw [h4,h6] at hs
      omega
    · have hs := ha.2.2.2.1 5 (by decide)
      change p 5=p 6 at hs
      rw [h5,h6] at hs
      omega
    · have hs := ha.2.2.2.2 6 (by decide) (by decide)
      rw [h6] at hs
      omega
    · have hs := ha.2.2.2.1 6 (by decide)
      change p 6=p 7 at hs
      rw [h6] at hs
      omega

private theorem predecessor_widths
    (K N L : Nat) (hL : 15≤L) (hKN : K+1=N) (hNL : N+1=L) :
    13≤K ∧ 14≤N ∧ 8≤K := by
  omega

def FifteenIncomingHistory (t L : Nat) (i : Nat → Nat) : Prop :=
  UniqueIncomingHistory t L i ∧
  Canonical (orbit 196 t) i L ∧
  15≤L ∧
  wordPrefix (columnSum i L) 6=[1,3,6,8,13,17] ∧
  columnSum i L 6=15 ∧
  9≤columnSum i L 7 ∧ columnSum i L 7≤14 ∧
  ∃ j N q K a b c d e f g h,
    Canonical (orbit 196 (t-1)) j N ∧
    Canonical (orbit 196 ((t-1)-1)) q K ∧
    14≤N ∧ 13≤K ∧ t-1<t ∧ (t-1)-1<t-1 ∧
    N+1=L ∧ K+1=N ∧
    nextWidth (columnSum j N) N=L ∧
    nextWidth (columnSum q K) K=N ∧
    (∀ k, k<L → nextColumns (columnSum j N) N k=columnSum i L k) ∧
    (∀ k, k<N → nextColumns (columnSum q K) K k=columnSum j N k) ∧
    DecimalDigits.carry (columnSum j N) N=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenTwoGrowingFrame K N L
      (columnSum q K) (columnSum j N) (columnSum i L) a b c d e f g h

theorem actual_first_growing_fifteen_incoming
    (t L : Nat) (i : Nat → Nat)
    (hL : 8≤L) (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (hi6 : columnSum i L 6=15)
    (hi7lo : 9≤columnSum i L 7) (hi7hi : columnSum i L 7≤14) :
    FifteenIncomingHistory t L i := by
  have hL7 : 7≤L := Nat.le_trans (by decide : 7≤8) hL
  have hL15 := fifteen_width_from_reflection (columnSum i L) L hL
    (canonical_admissible _ _ _ hi) hp hi6 hi7hi
  have unique := actual_one_three_six_eight_thirteen_seventeen_unique_incoming
    t L i hL7 hi hp
  have saved := unique
  obtain ⟨j,N,_f0,hj,hN,hagej,hNL,hnextj,hmapj,hgj,_hf0,hpj,
    _hl1,_hl2,_hl3,_hl4,_hl5,hjl6,
    _hr1,_hr2,_hr3,_hr4,_hr5,_hr6,_htransition⟩ := unique.2
  obtain ⟨q,K,hq,_hK,hageq,hKN,hnextq,hmapq,hgq⟩ :=
    actual_ten_two_four_four_nine_eight_growing_predecessor
      (t-1) N j hN hj hpj
  obtain ⟨hK13,hN14,hK8⟩ := predecessor_widths K N L hL15 hKN hNL
  obtain ⟨a,b,c,d,e,f,g,h,frame⟩ :=
    fifteen_two_growing_coupling
      (columnSum q K) (columnSum j N) (columnSum i L) K N L
      (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
      hK8 hKN hNL hgq hgj hmapq hmapj hpj hjl6 hi6 hi7lo hi7hi
  exact ⟨saved,hi,hL15,hp,hi6,hi7lo,hi7hi,j,N,q,K,a,b,c,d,e,f,g,h,
    hj,hq,hN14,hK13,hagej,hageq,hNL,hKN,hnextj,hnextq,hmapj,hmapq,hgj,hgq,frame⟩

theorem first_growing_fifteen_incoming_preserves_unique
    (t L : Nat) (i : Nat → Nat) (history : FifteenIncomingHistory t L i) :
    UniqueIncomingHistory t L i :=
  history.1

#print axioms actual_first_growing_fifteen_incoming
#print axioms first_growing_fifteen_incoming_preserves_unique

end Actual196FirstGrowingFifteenIncomingHistory
