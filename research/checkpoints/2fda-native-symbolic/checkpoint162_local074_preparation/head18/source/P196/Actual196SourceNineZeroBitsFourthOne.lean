import P196.Actual196SourceNineHeadEighteenZeroObstruction
import P196.Actual196SourceNineZeroBitsGrowingAncestry

/-!
Only the new fourth bit c of the SAME first growing source is restricted.
The original terminal bits p=q=0, its sixth coefficient F, both actual
growing predecessors, maps and carry indices are retained in full.
The head-eighteen finite obstruction is pending its first native gate.
-/
namespace Actual196SourceNineZeroBitsFourthOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196SourceNineZeroBitsGrowingAncestry
open Actual196SourceNineHeadEighteenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem czero_head_eighteen_shape
    (F E r nA mA : Nat) (s : List Nat)
    (hF : 14 ≤ F) (hFhi : F ≤ 16) (hE : E < 19)
    (hr : r < 2) (hnA : nA < 2) (hmA : mA < 2)
    (hAreverse : SevenColumn.carry E mA = nA)
    (hFframe : F = lowDigit E r + lowDigit (7+9*r) nA)
    (h : OverflowTail [11,5,2,7+9*r,E] s 18 1 1) :
    r = 1 ∧ ∃ p G, p < 2 ∧
      (G = 1 ∨ G = 2 ∨ G = 9 ∨ G = 10 ∨ G = 11) ∧
      s = [2+9*p,12,9,6,G] := by
  have _target_upper_bound := hFhi
  have _source_r_bound := hr
  obtain ⟨X,p,_s1,hs0,hX,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨u,hu,hrev0⟩ := tail0.outer_carry
  obtain ⟨hXeq,hXlow⟩ := growing_source_balance 9 2 1 X p u
    (by decide) (by decide) (by decide) hX hp hu
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceAdd,Nat.reduceMul] using hv0) hrev0
  rw [hXlow,hXeq] at tail0
  obtain ⟨Y,b,_s2,hs1,hY,hb,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨v,hv,hrev1⟩ := tail1.outer_carry
  obtain ⟨hYeq,hYlow⟩ := growing_source_balance 2 3 p Y b v
    (by decide) (by decide) hp hY hb hv hy1 hv1 hrev1
  rw [hYlow,hYeq] at tail1
  obtain ⟨Z,c,_s3,hs2,hZ,hc,_hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hrev2⟩ := tail2.outer_carry
  have hbOne : b = 1 := by
    by_cases hbZero : b = 0
    · rw [hbZero] at hv2
      have hlow : lowDigit (3+9*0) c = 3+c := by
        simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero]
        omega
      rw [hlow] at hv2
      omega
    · omega
  rw [hbOne] at hv2
  have hlow12 : lowDigit (3+9*1) c = 2+c := by
    simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd]
    omega
  have hcZero : c = 0 := by
    rw [hlow12] at hv2
    omega
  have hZdigit : lowDigit Z 1 = 0 := by
    rw [hlow12] at hv2
    omega
  have hZnine : Z = 9 := by
    rw [hcZero] at hrev2
    have hsplit := Nat.mod_add_div (Z+1) 10
    simp only [SevenColumn.carry] at hrev2
    simp only [SevenColumn.lowDigit] at hZdigit
    omega
  have hZlow : SevenColumn.carry Z b = 1 := by
    simpa only [hZnine,hbOne] using (show SevenColumn.carry 9 1 = 1 from rfl)
  rw [hZlow,hZnine,hcZero] at tail2
  obtain ⟨D,d0,_s4,hs3,hD,hd0,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hrev3⟩ := tail3.outer_carry
  have hdZero : d0 = 0 := by
    simp only [SevenColumn.carry] at hy3
    omega
  have hrOne : r = 1 := by
    rw [hdZero] at hv3
    have hlow9 : lowDigit 9 0 = 9 := rfl
    rw [hlow9] at hv3
    omega
  have hDdigit : lowDigit D 1 = 7 := by
    rw [hrOne,hdZero] at hv3
    change (D+1)%10 = 7
    simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] at hv3
    omega
  have hDsix : D = 6 := by
    rw [hdZero] at hrev3
    have hsplit := Nat.mod_add_div (D+1) 10
    simp only [SevenColumn.carry] at hrev3
    simp only [SevenColumn.lowDigit] at hDdigit
    omega
  have hDlow : SevenColumn.carry D 1 = 0 := by
    simpa only [hDsix] using (show SevenColumn.carry 6 1 = 0 from rfl)
  rw [hDlow,hDsix,hdZero] at tail3
  obtain ⟨G,n,_s5,hs4,hG,hn,_hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨z,hz,hrev4⟩ := tail4.outer_carry
  have hEnorm : E = G%10+6+n := by
    have hlow6 : lowDigit 6 n = 6+n := by
      simp only [SevenColumn.lowDigit]
      omega
    rw [hlow6] at hv4
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.add_assoc] using hv4
  have hFnorm : F = (E+1)%10+6+nA := by
    rw [hrOne] at hFframe
    have hlow16 : lowDigit (7+9*1) nA = 6+nA := by
      simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd]
      omega
    rw [hlow16] at hFframe
    simpa only [SevenColumn.lowDigit,Nat.add_assoc] using hFframe
  have hGchoices : G = 1 ∨ G = 2 ∨ G = 9 ∨ G = 10 ∨ G = 11 := by
    have hnCases : n = 0 ∨ n = 1 := by omega
    have hnACases : nA = 0 ∨ nA = 1 := by omega
    have hmACases : mA = 0 ∨ mA = 1 := by omega
    have hzCases : z = 0 ∨ z = 1 := by omega
    have hsplitG := Nat.mod_add_div G 10
    have hsplitE := Nat.mod_add_div (E+1) 10
    have hsplitGz := Nat.mod_add_div (G+z) 10
    have _boundE := hE
    simp only [SevenColumn.carry] at hrev4 hAreverse
    rcases hnCases with rfl | rfl <;>
      rcases hnACases with rfl | rfl <;>
      rcases hmACases with rfl | rfl <;>
      rcases hzCases with rfl | rfl <;>
      simp only [Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega
  cases tail4
  refine ⟨hrOne,p,G,hp,hGchoices,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hXeq,hYeq,hbOne,hZnine,hDsix]

def SourceNineZeroBitsFourthOneAncestry
    (t L F : Nat) (d : Nat → Nat) : Prop :=
  SourceNineZeroBitsGrowingAncestry t L F d ∧
  14 ≤ F ∧ F ≤ 16 ∧
  ∃ A K c r E,
    Canonical (orbit 196 (t-1)) A K ∧ K+1 = L ∧
    nextWidth (columnSum A K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum A K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum A K) K = 1 ∧
    c < 2 ∧ r < 2 ∧ E < 19 ∧ c = 1 ∧
    wordPrefix (columnSum A K) 6 = [9,11,5,2+9*c,7+9*r,E] ∧
    OverflowTail [1,7,7,9,F] (segment (columnSum A K) 1 5) 9 0 1 ∧
    DecimalDigits.carry (columnSum A K) 5 = r ∧
    DecimalDigits.carry (columnSum A K) (K-5) < 2 ∧
    DecimalDigits.carry (columnSum A K) (K-6) < 2 ∧
    SevenColumn.carry E (DecimalDigits.carry (columnSum A K) (K-6)) =
      DecimalDigits.carry (columnSum A K) (K-5) ∧
    F = lowDigit E r +
      lowDigit (7+9*r) (DecimalDigits.carry (columnSum A K) (K-5)) ∧
    ∃ B J,
      Canonical (orbit 196 (t-2)) B J ∧ J+1 = K ∧
      nextWidth (columnSum B J) J = K ∧
      (∀ i, i < K → nextColumns (columnSum B J) J i = columnSum A K i) ∧
      DecimalDigits.carry (columnSum B J) J = 1 ∧
      columnSum B J 0 = 18 ∧
      OverflowTail [11,5,2+9*c,7+9*r,E]
        (segment (columnSum B J) 1 5) 18 1 1

theorem refine_source_nine_zero_bits_fourth_one
    (t L F : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (history : SourceNineZeroBitsGrowingAncestry t L F d) :
    SourceNineZeroBitsFourthOneAncestry t L F d := by
  have historyCopy := history
  rcases historyCopy with ⟨hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hpA,htailA,
    hlowerA,hnA,hmA,hreverseA,hFframe,B,J,hB,hJK,hwB,hmapB,hoB,hBzero,hBtail⟩
  have hcOne : c = 1 := by
    by_cases hcZero : c = 0
    · have htail0 : OverflowTail [11,5,2,7+9*r,E]
          (segment (columnSum B J) 1 5) 18 1 1 := by
        simpa only [hcZero,Nat.mul_zero,Nat.add_zero] using hBtail
      obtain ⟨_hrOne,p,G,hp,hGchoices,hs⟩ := czero_head_eighteen_shape
        F E r (DecimalDigits.carry (columnSum A K) (K-5))
        (DecimalDigits.carry (columnSum A K) (K-6))
        (segment (columnSum B J) 1 5)
        hF hFhi hE hr hnA hmA hreverseA hFframe htail0
      have hpB : wordPrefix (columnSum B J) 6 = [18,2+9*p,12,9,6,G] := by
        change [columnSum B J 1,columnSum B J 2,columnSum B J 3,
          columnSum B J 4,columnSum B J 5] = [2+9*p,12,9,6,G] at hs
        change columnSum B J 0 ::
          [columnSum B J 1,columnSum B J 2,columnSum B J 3,
            columnSum B J 4,columnSum B J 5] = [18,2+9*p,12,9,6,G]
        rw [hBzero]
        exact congrArg (List.cons 18) hs
      exact False.elim (actual_source_nine_head_eighteen_zero_impossible
        (t-2) J p G B (by omega) hp hGchoices hB hpB)
    · omega
  exact ⟨history,hF,hFhi,A,K,c,r,E,hA,hKL,hwA,hmapA,hoA,hc,hr,hE,hcOne,
    hpA,htailA,hlowerA,hnA,hmA,hreverseA,hFframe,B,J,hB,hJK,hwB,hmapB,hoB,
    hBzero,hBtail⟩

#print axioms refine_source_nine_zero_bits_fourth_one

end Actual196SourceNineZeroBitsFourthOne
