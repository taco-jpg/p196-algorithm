import P196.Actual196C2BOneHFourteenExcludedHistory
import P196.Actual196C2BOneInnerNineSeventhCoupling

/-!
The new seventh/eighth restriction is attached to the SAME retained inner
sixth-nine history. Every previous record, incoming alternative, canonical
word, map and original bit is retained. The original terminal source supplies
the outer sixth cases; no additional nongrowing hypothesis is introduced.
The private four-prefix utility is an exact copy from accepted925d39a7,
with zero separate helper credit. Original-history native custody remains
separate from the standalone supplied-map core.
-/
namespace Actual196C2BOneInnerNineSeventhHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier
open Actual196C2BOneSixthCoupling Actual196C2BOneNongrowingLowFourth
open Actual196C2BOneNongrowingFixedReturn Actual196C2BOneFixedReturnLowerMode
open Actual196C2BOneFixedReturnOuterCoupling Actual196C2BOneFixedReturnBitZero
open Actual196C2BOneHFourteenPredecessor Actual196C2BOneHFourteenHistory
open Actual196C2BOneHFourteenExcludedHistory
open Actual196C2BOneInnerNineSeventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_four_frame
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩

private structure HNineOuterContext
    (L M : Nat) (F A E D S : Nat → Nat) : Prop where
  width : L+1=M
  a_admissible : Admissible M A
  e_admissible : Admissible M E
  d_admissible : Admissible M D
  s_admissible : Admissible M S
  grow_F : DecimalDigits.carry F L=1
  nongrow_A : DecimalDigits.carry A M=0
  nongrow_E : DecimalDigits.carry E M=0
  nongrow_D : DecimalDigits.carry D M=0
  map_FA : ∀ i, i<M → nextColumns F L i=A i
  map_AE : ∀ i, i<M → nextColumns A M i=E i
  map_ED : ∀ i, i<M → nextColumns E M i=D i
  map_DS : ∀ i, i<M → nextColumns D M i=S i
  f_four : F 4=4
  f_low_five : DecimalDigits.carry F 5=0
  a_low_five : DecimalDigits.carry A 5=0
  a_reverse_five : DecimalDigits.carry A (M-5)=0
  e_low_five : DecimalDigits.carry E 5=1
  e_reverse_five : DecimalDigits.carry E (M-5)=1
  d_low_five : DecimalDigits.carry D 5=1
  d_reverse_five : DecimalDigits.carry D (M-5)=0
  sixth_output_cases :
    S 5=7 ∨ S 5=8 ∨ S 5=9 ∨ S 5=16 ∨ S 5=17 ∨ S 5=18

def SameHNinePredecessorCoupling
    (t K L M k : Nat) (h : Nat → Nat)
    (U Q P F A E D S : Nat → Nat) : Prop :=
  ∃ r T a b s, Canonical (orbit 196 (t-1)) r T ∧
    9≤T ∧ T+1=K ∧
    nextWidth (columnSum r T) T=K ∧
    (∀ i, i<K → nextColumns (columnSum r T) T i=columnSum h K i) ∧
    DecimalDigits.carry (columnSum r T) T=1 ∧ a<2 ∧ b<2 ∧ s<2 ∧
    wordPrefix (columnSum r T) 5=[9,14,2+9*a,5+9*b,4+9*s] ∧
    DecimalDigits.carry (columnSum r T) 1=0 ∧
    DecimalDigits.carry (columnSum r T) 2=1 ∧
    DecimalDigits.carry (columnSum r T) 3=a ∧
    DecimalDigits.carry (columnSum r T) 4=b ∧
    DecimalDigits.carry (columnSum r T) 5=s ∧
    DecimalDigits.carry (columnSum r T) (T-1)=1 ∧
    DecimalDigits.carry (columnSum r T) (T-2)=a ∧
    DecimalDigits.carry (columnSum r T) (T-3)=b ∧
    DecimalDigits.carry (columnSum r T) (T-4)=s ∧
    columnSum h K 5≤14 ∧
    (columnSum h K 5=14 →
      a=1 ∧ b=0 ∧ s=0 ∧ SameFixedLowerFourteenPredecessor t K h r T) ∧
    HNineSeventhEighthRestriction T K L M s k
      (columnSum r T) (columnSum h K) U Q P F A E D S

def FixedLowNineSeventhSource
    (t L j n : Nat) (d p q u : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat) : Prop :=
  FixedLowNineGrowingSource t L j n d p q u ∧
  ∃ e K a b, Canonical (orbit 196 (t-1-1-1-1)) e K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum u L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ a=0 ∧
    wordPrefix (columnSum e K) 5=[10,4+9*a,7+9*b,7,9] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=0 ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=0 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    (b=0 →
      FixedLowerFourteenIncoming (t-1-1-1-1) K e ∧
      FixedLowerSixthCases
        (columnSum e K 5) (DecimalDigits.carry (columnSum e K) (K-6))
        (columnSum u L 5) (DecimalDigits.carry (columnSum u L) (L-6))
        (columnSum q L 5) (DecimalDigits.carry (columnSum q L) (L-6))
        (columnSum p L 5) (DecimalDigits.carry (columnSum p L) (L-6))
        n (columnSum d L 5) ∧
      OuterReturnSixthCases j n (columnSum d L 5) ∧
      (columnSum e K 5=9 → j=0) ∧
      (j=1 → columnSum e K 5=14 ∧
        DecimalDigits.carry (columnSum u L) (L-6)=1) ∧
      j=0 ∧ (columnSum d L 5=1 ∨ columnSum d L 5=2) ∧
      columnSum e K 5=9 ∧
      SameHNinePredecessorCoupling (t-1-1-1-1) K L M
        (DecimalDigits.carry (columnSum p L) (L-6)) e
        (columnSum u L) (columnSum q L) (columnSum p L) (columnSum d L)
        A E D S)

def FixedLowReturnNineSeventhHistory
    (t L j n : Nat) (d : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat) : Prop :=
  FixedLowReturnNineHistory t L j n d ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧ n<2 ∧
  wordPrefix (columnSum d L) 5=[10,4,16,3,4+n] ∧
  4≤t ∧ ∃ p q u,
    SameNongrowingFourStep t L d p L [10,4,16,3] [5,2,8,1] ∧
    SameNongrowingFourStep (t-1) L p q L [5,2,8,1] [2,11,3,10] ∧
    SameNongrowingFourStep (t-1-1) L q u L [2,11,3,10] [1,5,11,14] ∧
    columnSum p L 4=12 ∧
    DecimalDigits.carry (columnSum p L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum p L) (L-5)=n ∧
    columnSum q L 4=15 ∧
    DecimalDigits.carry (columnSum q L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum q L) (L-5)=1 ∧
    columnSum u L 4=17 ∧
    DecimalDigits.carry (columnSum u L) (L-4)=1 ∧
    DecimalDigits.carry (columnSum u L) (L-5)=0 ∧
    FixedLowNineSeventhSource t L j n d p q u M A E D S

def BOneNongrowingUpperNineSeventh
    (t L j c n : Nat) (d : Nat → Nat) (E D S : Nat → Nat) : Prop :=
  BOneNongrowingUpperFixedReturnNine t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0 ∧ b+r≤1 ∧ (b=1 → c=0 ∧ s=0) ∧
    (b=1 → FixedLowReturnHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnLowerHistory (t-1) K n e) ∧
    (b=1 → FixedLowReturnOuterHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnBitZeroHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnFourteenHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnNineHistory (t-1) K j n e) ∧
    (b=1 → FixedLowReturnNineSeventhHistory (t-1) K j n e L
      (columnSum d L) E D S)

def BOneNongrowingNineSeventhEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) (S : Nat → Nat) : Prop :=
  BOneNongrowingFixedReturnNineEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFixedReturn (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnLower (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnOuter (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnBitZero (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnFourteen (t-2) L j c n f ∧
    BOneNongrowingUpperFixedReturnNine (t-2) L j c n f ∧
    BOneNongrowingUpperNineSeventh (t-2) L j c n f
      (columnSum e L) (columnSum d L) S

def BOneNineSeventhHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneFixedReturnNineHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFixedReturnEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnLowerEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnOuterEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnBitZeroEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnFourteenEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingFixedReturnNineEarlierHistory (t-1) K j c n e ∧
      BOneNongrowingNineSeventhEarlierHistory (t-1) K j c n e (columnSum d L)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

private theorem refine_low_nine_seventh_history
    (t L j n : Nat) (d : Nat → Nat)
    (M : Nat) (A E D S : Nat → Nat)
    (old : FixedLowReturnNineHistory t L j n d)
    (houter : j=0 → n=0 →
      HNineOuterContext L M (columnSum d L) A E D S) :
    FixedLowReturnNineSeventhHistory t L j n d M A E D S := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hn,hprefix,ht,p,q,u,hP,hQ,hU,hP4,hPr4,hPr5,
    hQ4,hQr4,hQr5,hU4,hUr4,hUr5,hGrowing⟩ := old
  have hGrowingSaved := hGrowing
  obtain ⟨_hpreviousGrowing,e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcoupled⟩ := hGrowing
  refine ⟨hSaved,hd,hL,hn,hprefix,ht,p,q,u,hP,hQ,hU,hP4,hPr4,hPr5,
    hQ4,hQr4,hQr5,hU4,hUr4,hUr5,
    hGrowingSaved,e,K,a,b,he,hK,hKL,hw,hmap,hg,ha,hb,ha0,hpre,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,?_⟩
  intro hb0
  obtain ⟨hIncoming,hCases,hCut,hzero,hone,hj0,hSmall,hH9⟩ := hcoupled hb0
  have hCasesSaved := hCases
  obtain ⟨_hh,_hu,_hq,hkbit,hn0,hcases⟩ := hCases
  have hselected :
      DecimalDigits.carry (columnSum e K) (K-6)=1 ∧
      columnSum u L 5=9 ∧ DecimalDigits.carry (columnSum u L) (L-6)=0 ∧
      columnSum q L 5=9 ∧ DecimalDigits.carry (columnSum q L) (L-6)=1 ∧
      columnSum p L 5=0 ∧
      columnSum d L 5=1+DecimalDigits.carry (columnSum p L) (L-6) := by
    rcases hcases with h9 | h14a | h14b | h14c
    · exact h9.2
    · exact False.elim (by have hh:=h14a.1; omega)
    · exact False.elim (by have hh:=h14b.1; omega)
    · exact False.elim (by have hh:=h14c.1; omega)
  obtain ⟨hHr6,hU5,hUr6,hQ5,hQr6,hP5,hD5⟩ := hselected
  have ho := houter hj0 hn0
  have hH4 := congrArg (fun xs : List Nat => xs.getD 4 0) hpre
  change columnSum e K 4=9 at hH4
  have hPl4 : DecimalDigits.carry (columnSum p L) 4=0 := by
    have hh := (prefix_four_frame (columnSum p L) 5 2 8 1
      hP.2.2.2.2.2.2.1).2.2.2
    exact hh
  have hQl4 : DecimalDigits.carry (columnSum q L) 4=1 := by
    have hh := (prefix_four_frame (columnSum q L) 2 11 3 10
      hQ.2.2.2.2.2.2.1).2.2.2
    exact hh
  have hUl4 : DecimalDigits.carry (columnSum u L) 4=1 := by
    have hh := (prefix_four_frame (columnSum u L) 1 5 11 14
      hU.2.2.2.2.2.2.1).2.2.2
    exact hh
  have hPl5 : DecimalDigits.carry (columnSum p L) 5=1 := by
    change (columnSum p L 4+DecimalDigits.carry (columnSum p L) 4)/10=1
    rw [hP4,hPl4] <;> decide
  have hQl5 : DecimalDigits.carry (columnSum q L) 5=1 := by
    change (columnSum q L 4+DecimalDigits.carry (columnSum q L) 4)/10=1
    rw [hQ4,hQl4] <;> decide
  have hUl5 : DecimalDigits.carry (columnSum u L) 5=1 := by
    change (columnSum u L 4+DecimalDigits.carry (columnSum u L) 4)/10=1
    rw [hU4,hUl4] <;> decide
  have hPr50 : DecimalDigits.carry (columnSum p L) (L-5)=0 := by
    simpa only [hn0] using hPr5
  have hIncomingSaved := hIncoming
  obtain ⟨r,T,x,y,s,hr,hT,hTK,hRw,hRmap,hRg,hx,hy,hs,hRpre,
    hRl1,hRl2,hRl3,hRl4,hRl5,hRr1,hRr2,hRr3,hRr4,hHbound,hHfourteen⟩ := hIncoming
  have hR4 := congrArg (fun xs : List Nat => xs.getD 4 0) hRpre
  change columnSum r T 4=4+9*s at hR4
  have hframe : SameHNineReturnFrame T K L M s
      (DecimalDigits.carry (columnSum p L) (L-6))
      (columnSum r T) (columnSum e K) (columnSum u L) (columnSum q L)
      (columnSum p L) (columnSum d L) A E D S := by
    exact {
      width_R := hT
      width_RH := hTK
      width_HU := hKL
      width_FA := ho.width
      r_admissible := canonical_admissible _ _ _ hr
      h_admissible := canonical_admissible _ _ _ he
      u_admissible := canonical_admissible _ _ _ hU.1
      q_admissible := canonical_admissible _ _ _ hQ.1
      p_admissible := canonical_admissible _ _ _ hP.1
      f_admissible := canonical_admissible _ _ _ hd
      a_admissible := ho.a_admissible
      e_admissible := ho.e_admissible
      d_admissible := ho.d_admissible
      s_admissible := ho.s_admissible
      grow_R := hRg
      grow_H := hg
      nongrow_U := hU.2.2.2.2.1
      nongrow_Q := hQ.2.2.2.2.1
      nongrow_P := hP.2.2.2.2.1
      grow_F := ho.grow_F
      nongrow_A := ho.nongrow_A
      nongrow_E := ho.nongrow_E
      nongrow_D := ho.nongrow_D
      map_RH := hRmap
      map_HU := hmap
      map_UQ := hU.2.2.2.1
      map_QP := hQ.2.2.2.1
      map_PF := hP.2.2.2.1
      map_FA := ho.map_FA
      map_AE := ho.map_AE
      map_ED := ho.map_ED
      map_DS := ho.map_DS
      source_bit := hs
      return_bit := hkbit
      r_four := hR4
      r_low_five := hRl5
      h_four := hH4
      h_five := hH9
      h_low_five := hl5
      h_reverse_six := hHr6
      u_five := hU5
      u_low_five := hUl5
      u_reverse_five := hUr5
      u_reverse_six := hUr6
      q_five := hQ5
      q_low_five := hQl5
      q_reverse_five := hQr5
      q_reverse_six := hQr6
      p_five := hP5
      p_low_five := hPl5
      p_reverse_five := hPr50
      p_reverse_six := rfl
      f_four := ho.f_four
      f_five := hD5
      f_low_five := ho.f_low_five
      a_low_five := ho.a_low_five
      a_reverse_five := ho.a_reverse_five
      e_low_five := ho.e_low_five
      e_reverse_five := ho.e_reverse_five
      d_low_five := ho.d_low_five
      d_reverse_five := ho.d_reverse_five
      sixth_output_cases := ho.sixth_output_cases }
  exact ⟨hIncomingSaved,hCasesSaved,hCut,hzero,hone,hj0,hSmall,hH9,
    r,T,x,y,s,hr,hT,hTK,hRw,hRmap,hRg,hx,hy,hs,hRpre,
    hRl1,hRl2,hRl3,hRl4,hRl5,hRr1,hRr2,hRr3,hRr4,hHbound,hHfourteen,
    hnine_return_seventh_eighth_restriction T K L M s
      (DecimalDigits.carry (columnSum p L) (L-6))
      (columnSum r T) (columnSum e K) (columnSum u L) (columnSum q L)
      (columnSum p L) (columnSum d L) A E D S hframe⟩

private theorem refine_nongrowing_nine_seventh_earlier
    (t L j c n : Nat) (d : Nat → Nat) (S : Nat → Nat)
    (old : BOneNongrowingFixedReturnNineEarlierHistory t L j c n d)
    (hS : Admissible L S)
    (hngD : DecimalDigits.carry (columnSum d L) L=0)
    (hmapD : ∀ i, i<L → nextColumns (columnSum d L) L i=S i)
    (hraw : BOneSixthRawCases j n (S 5)) :
    BOneNongrowingNineSeventhEarlierHistory t L j c n d S := by
  have hSaved := old
  obtain ⟨_hprevious,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen,hUpperNine⟩ := old
  have hUpperSaved := hUpperNine
  obtain ⟨_hpreviousUpper,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen,hNine⟩ := hUpperNine
  refine ⟨hSaved,hd,hL,hj,hc,hn,hprefix,hFrame,ht,e,f,hE,hA,
    hE4,hEl,hEr,hA4,hAl,hAr,hUpperOld,hUpperLower,hUpperOuter,hUpperBitZero,
    hUpperFourteen,hUpperSaved,
    hUpperSaved,F,K,a,b,r,s,z,hF,hK,hKL,hw,hcols,hg,
    ha,hb,hr,hs,hz,hpre,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,
    htail,ha0,hbr,hbit,hReturn,hLower,hOuter,hBitZero,hFourteen,hNine,?_⟩
  intro hb1
  obtain ⟨hc0,hs0⟩ := hbit hb1
  apply refine_low_nine_seventh_history (t-2-1) K j n F L
    (columnSum f L) (columnSum e L) (columnSum d L) S (hNine hb1)
  intro hj0 hn0
  have hF4 : columnSum F K 4=4 := by
    have hh := congrArg (fun xs : List Nat => xs.getD 4 0) hpre
    change columnSum F K 4=4+c+n+c*j*n+9*s at hh
    simpa only [hc0,hn0,hs0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hh
  have hFl0 : DecimalDigits.carry (columnSum F K) 5=0 := by
    simpa only [hs0] using hl5
  have hAl0 : DecimalDigits.carry (columnSum f L) 5=0 := by
    simpa only [hc0] using hAl
  have hAr0 : DecimalDigits.carry (columnSum f L) (L-5)=0 := by
    simpa only [hc0,hn0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hAr
  have hEl1 : DecimalDigits.carry (columnSum e L) 5=1 := by
    simpa only [hc0,Nat.add_zero] using hEl
  have hEr1 : DecimalDigits.carry (columnSum e L) (L-5)=1 := by
    simpa only [hn0,Nat.mul_zero,Nat.add_zero] using hEr
  have hDl1 : DecimalDigits.carry (columnSum d L) 5=1 := by
    simpa only [hc0,Nat.add_zero] using hFrame.2.2.1
  have hDr0 : DecimalDigits.carry (columnSum d L) (L-5)=0 := by
    simpa only [hj0,hn0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hFrame.2.2.2
  have hraw0 : S 5=7 ∨ S 5=8 ∨ S 5=9 ∨ S 5=16 ∨ S 5=17 ∨ S 5=18 := by
    simpa [BOneSixthRawCases,hj0,hn0] using hraw
  exact {
    width := hKL
    a_admissible := canonical_admissible _ _ _ hA.1
    e_admissible := canonical_admissible _ _ _ hE.1
    d_admissible := canonical_admissible _ _ _ hd
    s_admissible := hS
    grow_F := hg
    nongrow_A := hA.2.2.2.2.1
    nongrow_E := hE.2.2.2.2.1
    nongrow_D := hngD
    map_FA := hcols
    map_AE := hA.2.2.2.1
    map_ED := hE.2.2.2.1
    map_DS := hmapD
    f_four := hF4
    f_low_five := hFl0
    a_low_five := hAl0
    a_reverse_five := hAr0
    e_low_five := hEl1
    e_reverse_five := hEr1
    d_low_five := hDl1
    d_reverse_five := hDr0
    sixth_output_cases := hraw0 }

theorem refine_bone_nine_seventh_history
    (t L j c n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (old : BOneFixedReturnNineHistory t L j c n d)
    (hSixth : BOneSixthCases j c n (columnSum d L 5)) :
    BOneNineSeventhHistory t L j c n d := by
  have hSaved := old
  obtain ⟨_hprevious,e,K,he,hK,ht,hw,hcols,hmodes⟩ := old
  refine ⟨hSaved,e,K,he,hK,ht,hw,hcols,?_⟩
  rcases hmodes with
    ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen,hnine⟩ | hg
  · refine Or.inl ⟨hng,hKL,hp,hframe,hearlier,hlower,houter,hbitzero,hfourteen,hnine,?_⟩
    apply refine_nongrowing_nine_seventh_earlier
      (t-1) K j c n e (columnSum d L) hnine
    · simpa only [hKL] using canonical_admissible _ _ _ hd
    · exact hng
    · intro i hi
      exact hcols i (by omega)
    · exact hSixth.1
  · exact Or.inr hg

theorem bone_nine_seventh_preserves_history
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneNineSeventhHistory t L j c n d) :
    BOneFixedReturnNineHistory t L j c n d :=
  history.1

#print axioms refine_bone_nine_seventh_history
#print axioms bone_nine_seventh_preserves_history

end Actual196C2BOneInnerNineSeventhHistory
