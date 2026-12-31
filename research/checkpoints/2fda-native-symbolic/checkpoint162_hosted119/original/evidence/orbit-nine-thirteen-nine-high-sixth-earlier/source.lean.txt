import P196.Actual196NineThirteenNineHighBit
import P196.Actual196FourSixteenFourteenNineHighSixthEarlier

/-!
The existing first incoming witness is retained literally. Only s=1 gains
the SAME sixth coefficient, complementary reverse port and two earlier
actual predecessors. Both original modes and all s=0 alternatives remain.
-/
namespace Actual196NineThirteenNineHighSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196FourSixteenFourteenNineHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineThirteenNineEarlierAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem fourth_nine_source_sixth
    (K v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (ha : Admissible K q)
    (hmode : DecimalDigits.carry q K=0)
    (hp : wordPrefix q 5=[4,16,14,9,6])
    (hout4 : nextColumns q K 4=14)
    (hout5 : nextColumns q K 5=15+v) :
    q 5=17+v ∧ DecimalDigits.carry q 6=1 ∧
      DecimalDigits.carry q (K-5)=1 ∧
      DecimalDigits.carry q (K-6)+v=1 := by
  have hq0 : q 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=6 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hl4 : DecimalDigits.carry q 4=1 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,
      Nat.reduceAdd,Nat.reduceDiv]
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hl4]
    rfl
  let b := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have hb : b<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    omega
  have hn : n<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    omega
  have hem4 := (nineThirteenNineEarlierAccepted% nongrowing_emission)
    q K 4 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout4,hq4,hl4] at hem4
  change 14=lowDigit 6 1+lowDigit 6 b at hem4
  have hb1 : b=1 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem4
    omega
  have hr5 := (nineThirteenNineEarlierAccepted% reverse_frame)
    q K 5 ha (by omega)
  change SevenColumn.carry (q 5) n=b at hr5
  rw [hb1] at hr5
  have hem5 := (nineThirteenNineEarlierAccepted% nongrowing_emission)
    q K 5 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout5,hl5] at hem5
  change 15+v=lowDigit (q 5) 0+lowDigit (q 5) n at hem5
  have hq5bound := ha.2.2.1 5 (by omega)
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hr5 hem5
  have hq5large : 10≤q 5 := by
    by_cases hsmall : q 5≤9
    · have hq9 : q 5=9 := by omega
      have hn1 : n=1 := by omega
      rw [hq9,hn1] at hem5
      simp only [Nat.reduceAdd,Nat.reduceMod] at hem5
      omega
    · omega
  have hlow0 : q 5%10=q 5-10 := by omega
  have hlown : (q 5+n)%10=q 5+n-10 := by omega
  rw [hlow0,hlown] at hem5
  have hresult : q 5=17+v ∧ n+v=1 := by omega
  have hl6 : DecimalDigits.carry q 6=1 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=1
    rw [hresult.1,hl5]
    simp only [SevenColumn.carry,Nat.add_zero]
    omega
  exact ⟨hresult.1,hl6,hb1,hresult.2⟩

def NineThirteenNineHighSixthEarlierHistory
    (t L v s : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
       wordPrefix (columnSum e K) 5=[4,16,14,9,6])) ∨
     (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K))) ∧
    (s=1 → K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 5=[4,16,14,9,6]) ∧
    (s=1 →
      wordPrefix (columnSum e K) 6=[4,16,14,9,6,17+v] ∧
      DecimalDigits.carry (columnSum e K) 6=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-6)+v=1 ∧
      FourSixteenNineHighSixthEarlierHistory (t-1) K v e)

theorem refine_nine_thirteen_nine_high_sixth_earlier
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineHighBitHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh⟩ := old
  refine ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,?_⟩
  intro hs1
  obtain ⟨hKL,hmode,hprefix⟩ := hhigh hs1
  have hA4 : columnSum d L 4=14 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hA5 : columnSum d L 5=15+v := by
    have h : columnSum d L 5=6+v+9*s :=
      congrArg (fun xs : List Nat => xs.getD 5 0) hp
    simp only [hs1,Nat.mul_one] at h
    omega
  have hout4 : nextColumns (columnSum e K) K 4=14 :=
    (hcols 4 (by omega)).trans hA4
  have hout5 : nextColumns (columnSum e K) K 5=15+v :=
    (hcols 5 (by omega)).trans hA5
  obtain ⟨hB5,hl6,hb5,hb6⟩ := fourth_nine_source_sixth K v (columnSum e K)
    hK hv (canonical_admissible _ _ _ he) hmode hprefix hout4 hout5
  have hB0 : columnSum e K 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have hB1 : columnSum e K 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have hB2 : columnSum e K 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hB3 : columnSum e K 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have hB4 : columnSum e K 4=6 := congrArg (fun xs : List Nat => xs.getD 4 0) hprefix
  have hprefix6 : wordPrefix (columnSum e K) 6=[4,16,14,9,6,17+v] := by
    change [columnSum e K 0,columnSum e K 1,columnSum e K 2,
      columnSum e K 3,columnSum e K 4,columnSum e K 5]=_
    rw [hB0,hB1,hB2,hB3,hB4,hB5]
  exact ⟨hprefix6,hl6,hb5,hb6,
    actual_four_sixteen_fourteen_nine_high_sixth_earlier
      (t-1) K v e hK hv he hprefix6⟩

theorem nine_thirteen_nine_high_sixth_earlier_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineHighBitHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,_earlier⟩ := h
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh⟩

theorem actual_nine_thirteen_nine_high_sixth_earlier
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineHighSixthEarlierHistory t L v s d :=
  refine_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hp
    (actual_nine_thirteen_nine_high_bit t L v s d hL hv hs hd hp)

#print axioms refine_nine_thirteen_nine_high_sixth_earlier
#print axioms nine_thirteen_nine_high_sixth_earlier_preserves
#print axioms actual_nine_thirteen_nine_high_sixth_earlier

end Actual196NineThirteenNineHighSixthEarlier
