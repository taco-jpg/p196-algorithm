import P196.Actual196FiveFamilyFinalFZeroNongrowingBalances

/-!
Four actual nongrowing predecessors of the retained SAME F-zero witness.
Each transition keeps its complete canonical source, width map, full column map,
actual overflow carry and the complete five-column NoOverflow relation.
No original time premise is added.
-/
namespace Actual196FiveFamilyFinalFZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196FiveFamilyFinalFZeroBalances

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FinalFZeroStep
    (t L K mode : Nat) (d e : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode

def FinalFZeroFirstBlock
    (t L : Nat) (d e4 : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
    wordPrefix (columnSum d L) 5 = [16,10,14,4,0] ∧
    ∃ e1 e2 e3 E3 E4,
      (E3 = 4 ∨ E3 = 9) ∧ (E4 = 2 ∨ E4 = 4) ∧
      FinalFZeroStep t L L 0 d e1 ∧
      FinalFZeroStep (t-1) L L 0 e1 e2 ∧
      FinalFZeroStep (t-2) L L 0 e2 e3 ∧
      FinalFZeroStep (t-3) L L 0 e3 e4 ∧
      Canonical (orbit 196 (t-4)) e4 L ∧
      wordPrefix (columnSum e1 L) 5 = [8,5,7,2,0] ∧
      wordPrefix (columnSum e2 L) 5 = [4,2,13,10,9] ∧
      wordPrefix (columnSum e3 L) 5 = [2,1,6,15,E3] ∧
      wordPrefix (columnSum e4 L) 5 = [1,0,13,7,E4] ∧
      NoOverflow [16,10,14,4,0] (wordPrefix (columnSum e1 L) 5) 0 0 ∧
      NoOverflow [8,5,7,2,0] (wordPrefix (columnSum e2 L) 5) 0 0 ∧
      NoOverflow [4,2,13,10,9] (wordPrefix (columnSum e3 L) 5) 0 0 ∧
      NoOverflow [2,1,6,15,E3] (wordPrefix (columnSum e4 L) 5) 0 0

/- Private projection of the existing complete actual_nongrowing_five_relation;
   zero new structural credit. -/
private theorem actual_same_zero_step
    (t L a b c d E : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [a,b,c,d,E])
    (hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [a,b,c,d,E] →
      DecimalDigits.carry q K = 0) :
    ∃ e, FinalFZeroStep t L L 0 digits e ∧
      NoOverflow [a,b,c,d,E] (wordPrefix (columnSum e L) 5) 0 0 := by
  obtain ⟨e,K,he,hKL,hw,hmap,ho,hno⟩ :=
    Actual196FiveFamilyFinalF.actual_nongrowing_five_relation
      t L a b c d E digits hL hd hp hmode
  subst K
  exact ⟨e,⟨he,hw,hmap,ho⟩,hno⟩

theorem actual_final_f_zero_first_block
    (t L : Nat) (digits : Nat → Nat) (hL : 9 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [16,10,14,4,0]) :
    ∃ e4, FinalFZeroFirstBlock t L digits e4 := by
  obtain ⟨e1,step1,no1⟩ := actual_same_zero_step t L 16 10 14 4 0
    digits (by omega) hd hp (by
      intro q K ha _hK hip
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0 = 16 at hhead
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hp1 := ng_final_f_zero _ no1
  have he1 : Canonical (orbit 196 (t-1)) e1 L := step1.1
  obtain ⟨e2,step2,no2⟩ := actual_same_zero_step (t-1) L 8 5 7 2 0
    e1 (by omega) he1 hp1 (by
      intro q K ha hK hip
      apply short_forward_nongrowing 8 [5,7,2,0] (by decide) (by decide)
        ?_ q K ha (by change 5 ≤ K; omega) hip
      intro src h
      obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
      simp only [SevenColumn.lowDigit] at hv
      omega)
  have hp2 := ng_final_f_zero_eight _ no2
  have he2 : Canonical (orbit 196 (t-2)) e2 L := by
    simpa only [Nat.sub_sub] using step2.1
  obtain ⟨e3,step3,no3⟩ := actual_same_zero_step (t-2) L 4 2 13 10 9
    e2 (by omega) he2 hp2 (by
      intro q K ha hK hip
      apply short_forward_nongrowing 4 [2,13,10,9] (by decide) (by decide)
        ?_ q K ha (by change 5 ≤ K; omega) hip
      intro src h
      obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
      simp only [SevenColumn.lowDigit] at hv
      omega)
  have hs3 := ng_final_f_zero_four _ no3
  have hex3 : ∃ E3, (E3 = 4 ∨ E3 = 9) ∧
      wordPrefix (columnSum e3 L) 5 = [2,1,6,15,E3] := by
    rcases hs3 with hs3 | hs3
    · exact ⟨4,Or.inl rfl,hs3⟩
    · exact ⟨9,Or.inr rfl,hs3⟩
  obtain ⟨E3,hE3,hp3⟩ := hex3
  have he3 : Canonical (orbit 196 (t-3)) e3 L := by
    simpa only [Nat.sub_sub] using step3.1
  obtain ⟨e4,step4,no4⟩ := actual_same_zero_step (t-3) L 2 1 6 15 E3
    e3 (by omega) he3 hp3 (by
      intro q K ha hK hip
      apply short_forward_nongrowing 2 [1,6,15,E3] (by decide) (by decide)
        ?_ q K ha (by change 5 ≤ K; omega) hip
      intro src h
      obtain ⟨a,z,_s1,_hs1,ha1,hz,hy,hv,tail1⟩ := overflow_uncons h
      obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
        2 1 a z (by decide) (by decide) ha1 hz hy hv
      rw [hlow,ha9,hz0] at tail1
      obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hm := Nat.mod_lt (b+1) (by decide : 0 < 10)
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega)
  have hs4 := ng_final_f_zero_two E3 hE3 _ no4
  have hex4 : ∃ E4, (E4 = 2 ∨ E4 = 4) ∧
      wordPrefix (columnSum e4 L) 5 = [1,0,13,7,E4] := by
    rcases hs4 with hs4 | hs4
    · exact ⟨2,Or.inl rfl,hs4⟩
    · exact ⟨4,Or.inr rfl,hs4⟩
  obtain ⟨E4,hE4,hp4⟩ := hex4
  have he4 : Canonical (orbit 196 (t-4)) e4 L := by
    simpa only [Nat.sub_sub] using step4.1
  exact ⟨e4,hd,hp,e1,e2,e3,E3,E4,hE3,hE4,
    step1,step2,step3,step4,he4,hp1,hp2,hp3,hp4,no1,no2,no3,no4⟩

end Actual196FiveFamilyFinalFZeroHistory

#print axioms Actual196FiveFamilyFinalFZeroHistory.actual_final_f_zero_first_block
