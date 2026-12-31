import P196.Actual196FiveSeventeenNineEightEarlier
import P196.Actual196OneNineEightSevenGrowingRestriction

/-!
SAME E/F/H ancestry with the genuine growing source of the retained H.
The complete preceding history and both H fifth-column alternatives are
preserved. This file only composes the supplied earlier history with the
generic [1,9,8,7] source restriction.
-/
namespace Actual196FiveSeventeenNineEightGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FiveSeventeenNineEightEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FiveSeventeenNineEightGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧ ∃ f K h M w,
    Canonical (orbit 196 (t-1)) f K ∧ 11≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum f K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum f K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum f K) K=0 ∧
    wordPrefix (columnSum f K) 6=[2,18,16,15,9,3] ∧
    DecimalDigits.carry (columnSum f K) 6=0 ∧
    DecimalDigits.carry (columnSum f K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum f K) (K-6)=1 ∧
    Canonical (orbit 196 (t-2)) h M ∧ 11≤M ∧ M=K ∧ t-2<t-1 ∧
    nextWidth (columnSum h M) M=K ∧
    (∀ i, i<K → nextColumns (columnSum h M) M i=columnSum f K i) ∧
    DecimalDigits.carry (columnSum h M) M=0 ∧ w<2 ∧
    wordPrefix (columnSum h M) 6=[1,9,8,7,9+5*w,11] ∧
    DecimalDigits.carry (columnSum h M) 5=w ∧
    DecimalDigits.carry (columnSum h M) 6=1 ∧
    DecimalDigits.carry (columnSum h M) (M-5)=1 ∧
    DecimalDigits.carry (columnSum h M) (M-6)+w=1 ∧
    ∃ g N, Canonical (orbit 196 (t-3)) g N ∧ 10≤N ∧ N+1=M ∧ t-3<t-2 ∧
      nextWidth (columnSum g N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum g N) N i=columnSum h M i) ∧
      DecimalDigits.carry (columnSum g N) N=1 ∧
      wordPrefix (columnSum g N) 4=[10,17,0,16]

theorem refine_five_seventeen_nine_eight_growing
    (t L : Nat) (d : Nat → Nat)
    (old : FiveSeventeenNineEightEarlierHistory t L d) :
    FiveSeventeenNineEightGrowingHistory t L d := by
  obtain ⟨hL11,f,K,h,M,w,hf,hK,hKL,hageF,hwidthF,hcolsF,hmodeF,hprefixF,
    fl6,fb5,fb6,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,hprefixH,
    hl5,hl6,hb5,hb6⟩ := old
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hprefixH
  change wordPrefix (columnSum h M) 4=[1,9,8,7] at hp4
  obtain ⟨g,N,hg,_hN,hageG,hNM,hwidthG,hcolsG,hmodeG,hprefixG⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_one_nine_eight_seven_growing_source
      (t-2) M h (by omega) hh hp4
  have htime : t-2-1=t-3 := by omega
  rw [htime] at hg hageG
  exact ⟨hL11,f,K,h,M,w,hf,hK,hKL,hageF,hwidthF,hcolsF,hmodeF,hprefixF,
    fl6,fb5,fb6,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,hprefixH,
    hl5,hl6,hb5,hb6,g,N,hg,by omega,hNM,hageG,hwidthG,hcolsG,hmodeG,hprefixG⟩

theorem five_seventeen_nine_eight_growing_preserves
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSeventeenNineEightGrowingHistory t L d) :
    FiveSeventeenNineEightEarlierHistory t L d := by
  obtain ⟨hL11,f,K,h,M,w,hf,hK,hKL,hageF,hwidthF,hcolsF,hmodeF,hprefixF,
    fl6,fb5,fb6,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,hprefixH,
    hl5,hl6,hb5,hb6,_growing⟩ := history
  exact ⟨hL11,f,K,h,M,w,hf,hK,hKL,hageF,hwidthF,hcolsF,hmodeF,hprefixF,
    fl6,fb5,fb6,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,hprefixH,
    hl5,hl6,hb5,hb6⟩

theorem actual_five_seventeen_nine_eight_growing
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) :
    FiveSeventeenNineEightGrowingHistory t L d :=
  refine_five_seventeen_nine_eight_growing t L d
    (actual_five_seventeen_nine_eight_earlier t L d hL hd hp)

def ElevenFifteenTenGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 7≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [11,15,10,3,9,18] (wordPrefix (columnSum e K) 6) 0 0 ∧
    wordPrefix (columnSum e K) 6=[5,17,14,11,9,8] ∧
    FiveSeventeenNineEightGrowingHistory (t-1) K e

theorem refine_eleven_fifteen_ten_growing
    (t L : Nat) (d : Nat → Nat)
    (old : ElevenFifteenTenEarlierHistory t L d) :
    ElevenFifteenTenGrowingHistory t L d := by
  obtain ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,earlier⟩ := old
  exact ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,
    refine_five_seventeen_nine_eight_growing (t-1) K e earlier⟩

theorem eleven_fifteen_ten_growing_preserves
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenFifteenTenGrowingHistory t L d) :
    ElevenFifteenTenEarlierHistory t L d := by
  obtain ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,earlier⟩ := history
  exact ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,
    five_seventeen_nine_eight_growing_preserves (t-1) K e earlier⟩

theorem actual_eleven_six_one_high_sixth_growing
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenGrowingHistory t L d := by
  obtain ⟨ha1,hb1,old⟩ := actual_eleven_six_one_high_sixth_earlier
    t L a b d hL ha hb hd hp
  exact ⟨ha1,hb1,refine_eleven_fifteen_ten_growing t L d old⟩

#print axioms refine_five_seventeen_nine_eight_growing
#print axioms five_seventeen_nine_eight_growing_preserves
#print axioms actual_five_seventeen_nine_eight_growing
#print axioms refine_eleven_fifteen_ten_growing
#print axioms eleven_fifteen_ten_growing_preserves
#print axioms actual_eleven_six_one_high_sixth_growing

end Actual196FiveSeventeenNineEightGrowingHistory
