import P196.Actual196NineThirteenNineIncoming
import P196.Actual196FourSixteenFourteenLowFourthHighSixth

/-!
The original high sixth bit narrows only the nongrowing incoming arm.
All old witnesses, widths, maps, modes and growing ports remain literal
fields. The fourth-nine/source-nine nongrowing row remains open.
-/
namespace Actual196NineThirteenNineHighBit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196FourSixteenFourteenLowFourthHighSixth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineThirteenHighBitAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem fourth_four_source_sixth
    (K v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hv : v<2) (ha : Admissible K q)
    (hmode : DecimalDigits.carry q K=0)
    (hp : wordPrefix q 5=[4,16,14,4,7])
    (hout4 : nextColumns q K 4=14)
    (hout5 : nextColumns q K 5=15+v) : q 5=7+v := by
  have hq0 : q 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=7 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hl4 : DecimalDigits.carry q 4=0 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,
      Nat.reduceAdd,Nat.reduceDiv]
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hl4]
    rfl
  let b := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have hb : b<2 := by
    have hh := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (Nat.sub_le K 5)
    omega
  have hn : n<2 := by
    have hh := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    omega
  have hem4 := (nineThirteenHighBitAccepted% nongrowing_emission)
    q K 4 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout4,hq4,hl4] at hem4
  change 14=lowDigit 7 0+lowDigit 7 b at hem4
  have hb0 : b=0 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hem4
    omega
  have hr5 := (nineThirteenHighBitAccepted% reverse_frame)
    q K 5 ha (by omega)
  change SevenColumn.carry (q 5) n=b at hr5
  rw [hb0] at hr5
  have hem5 := (nineThirteenHighBitAccepted% nongrowing_emission)
    q K 5 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout5,hl5] at hem5
  change 15+v=lowDigit (q 5) 0+lowDigit (q 5) n at hem5
  have hq5bound := ha.2.2.1 5 (by omega)
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hr5 hem5
  rcases (show v=0 ∨ v=1 by omega) with hv0 | hv1
  · rw [hv0] at hem5 ⊢
    omega
  · rw [hv1] at hem5 ⊢
    omega

def NineThirteenNineHighBitHistory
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
      wordPrefix (columnSum e K) 5=[4,16,14,9,6])

theorem refine_nine_thirteen_nine_high_bit
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineIncomingHistory t L v s d) :
    NineThirteenNineHighBitHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes⟩ := old
  refine ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,?_⟩
  intro hs1
  rcases hmodes with ⟨hKL,hmode,hprefix⟩ | ⟨_hKL,_hmode,hs0,_hframe⟩
  · rcases hprefix with hfour | hnine
    · let q := columnSum e K
      have ha : Admissible K q := canonical_admissible _ _ _ he
      change wordPrefix q 5=[4,16,14,4,7] at hfour
      have hq0 : q 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hfour
      have hq1 : q 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) hfour
      have hq2 : q 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hfour
      have hq3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hfour
      have hq4 : q 4=7 := congrArg (fun xs : List Nat => xs.getD 4 0) hfour
      have hK7 : 7≤K := by
        by_cases hK6 : K=6
        · have hreflect := ha.2.2.2.1 1 (by omega)
          rw [show K-1-1=4 by omega,hq1,hq4] at hreflect
          omega
        · omega
      have hA4 : columnSum d L 4=14 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hp
      have hA5 : columnSum d L 5=15+v := by
        have hh : columnSum d L 5=6+v+9*s :=
          congrArg (fun xs : List Nat => xs.getD 5 0) hp
        simp only [hs1,Nat.mul_one] at hh
        omega
      have hout4 : nextColumns q K 4=14 :=
        (hcols 4 (by omega)).trans hA4
      have hout5 : nextColumns q K 5=15+v :=
        (hcols 5 (by omega)).trans hA5
      have hq5 := fourth_four_source_sixth K v q hK hv ha hmode hfour hout4 hout5
      have hprefix6 : wordPrefix q 6=[4,16,14,4,7,7+v] := by
        change [q 0,q 1,q 2,q 3,q 4,q 5]=_
        rw [hq0,hq1,hq2,hq3,hq4,hq5]
      exact False.elim (actual_four_sixteen_fourteen_four_seven_high_sixth_impossible
        (t-1) K v e hK7 hv he hprefix6)
    · exact ⟨hKL,hmode,hnine⟩
  · omega

theorem nine_thirteen_nine_high_bit_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineHighBitHistory t L v s d) :
    NineThirteenNineIncomingHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,_high⟩ := h
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hmodes⟩

theorem actual_nine_thirteen_nine_high_bit
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineHighBitHistory t L v s d :=
  refine_nine_thirteen_nine_high_bit t L v s d hL hv hp
    (actual_nine_thirteen_nine_incoming_history t L v s d hL hv hs hd hp)

#print axioms refine_nine_thirteen_nine_high_bit
#print axioms nine_thirteen_nine_high_bit_preserves
#print axioms actual_nine_thirteen_nine_high_bit

end Actual196NineThirteenNineHighBit
