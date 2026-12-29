import P196.Actual196FiveFamilyFinalFZeroMiddleBlock
import P196.Actual196FiveFamilyFinalFZeroQBits

/-!
Two same-width nongrowing predecessors and one genuine growing predecessor
attach the exact conditional Q bit restriction to the retained F-zero ancestry.
The full original maps, every scalar relation, and all remaining fifth values
are retained on the SAME chosen witnesses.
-/
namespace Actual196FiveFamilyFinalFZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FiveFamilyFinalFZeroBalances

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FinalFZeroLastBlock
    (t H C D J : Nat) (digits e9 : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) digits H ∧
    wordPrefix (columnSum digits H) 5 = [9,9,13,C,D] ∧
    ∃ e7 e8 B F E a b c d,
      J+1 = H ∧ 6 ≤ J ∧
      ((B = 4 ∧ F = 4) ∨ (B = 9 ∧ F = 4) ∨
        (B = 9 ∧ F = 9) ∨ (B = 8 ∧ F = 10) ∨
        (B = 8 ∧ F = 9) ∨ (B = 8 ∧ F = 14)) ∧
      (E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9) ∧
      a < 2 ∧ b < 2 ∧ c < 2 ∧ d < 2 ∧ a = 0 ∧ b = 1 ∧
      FinalFZeroStep t H H 0 digits e7 ∧
      FinalFZeroStep (t-1) H H 0 e7 e8 ∧
      FinalFZeroStep (t-2) H J 1 e8 e9 ∧
      Canonical (orbit 196 (t-3)) e9 J ∧
      wordPrefix (columnSum e7 H) 5 = [4,14,16,B,F] ∧
      wordPrefix (columnSum e8 H) 5 = [2,7,8,4,E] ∧
      wordPrefix (columnSum e9 J) 5 = [11,5+9*a,3+9*b,1+9*c,E-1+9*d] ∧
      wordPrefix (columnSum e9 J) 5 = [11,5,12,1+9*c,E-1+9*d] ∧
      NoOverflow [9,9,13,C,D] (wordPrefix (columnSum e7 H) 5) 0 0 ∧
      NoOverflow [4,14,16,B,F] (wordPrefix (columnSum e8 H) 5) 0 0 ∧
      OverflowTail [7,8,4,E] (segment (columnSum e9 J) 1 4) 11 1 1

theorem actual_final_f_zero_last_block
    (t H C D : Nat) (digits : Nat → Nat) (hH : 7 ≤ H)
    (hcase : (C = 0 ∧ D = 0) ∨ (C = 9 ∧ D = 9) ∨
      (C = 18 ∧ D = 0) ∨ (C = 18 ∧ D = 9))
    (hd : Canonical (orbit 196 t) digits H)
    (hp : wordPrefix (columnSum digits H) 5 = [9,9,13,C,D]) :
    ∃ e9 J, FinalFZeroLastBlock t H C D J digits e9 := by
  obtain ⟨e7,K7,he7,hK7,hw7,hmap7,ho7,no7⟩ :=
    Actual196FiveFamilyFinalF.actual_nongrowing_five_relation
      t H 9 9 13 C D digits (by omega) hd hp (by
        intro q K ha hK hip
        have hip3 := Actual196FiveFamilyFinalF.first_three_of_five
          (nextColumns q K) 9 9 13 C D hip
        exact Actual196FiveFamilyFinalFReuse.forward_nine_nine_large_nongrowing
          q K 13 ha (by omega) (by decide) hip3)
  subst K7
  have step7 : FinalFZeroStep t H H 0 digits e7 := ⟨he7,hw7,hmap7,ho7⟩
  have hs7 := ng_final_f_zero_nine_cases C D hcase _ no7
  have hex7 : ∃ B F,
      ((B = 4 ∧ F = 4) ∨ (B = 9 ∧ F = 4) ∨
        (B = 9 ∧ F = 9) ∨ (B = 8 ∧ F = 10) ∨
        (B = 8 ∧ F = 9) ∨ (B = 8 ∧ F = 14)) ∧
      wordPrefix (columnSum e7 H) 5 = [4,14,16,B,F] := by
    rcases hs7 with ⟨A,B,hs⟩ | hs | hs | hs | hs | hs | hs
    · have ht7 := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
        (t-1) H e7 hH he7
      have hp7four := Actual196FiveFamilyFinalF.first_four_of_five
        (columnSum e7 H) 4 9 16 A B hs
      exact False.elim (Actual196FiveFamilyFinalFReuse.actual_four_nine_sixteen_impossible
        (t-1) H A e7 (by omega) (by omega) he7 hp7four)
    · exact ⟨4,4,by omega,hs⟩
    · exact ⟨9,4,by omega,hs⟩
    · exact ⟨9,9,by omega,hs⟩
    · exact ⟨8,10,by omega,hs⟩
    · exact ⟨8,9,by omega,hs⟩
    · exact ⟨8,14,by omega,hs⟩
  obtain ⟨B,F,hcase7,hp7⟩ := hex7
  obtain ⟨e8,K8,he8,hK8,hw8,hmap8,ho8,no8⟩ :=
    Actual196FiveFamilyFinalF.actual_nongrowing_five_relation
      (t-1) H 4 14 16 B F e7 (by omega) he7 hp7 (by
        intro q K ha hK hip
        apply short_forward_nongrowing 4 [14,16,B,F] (by decide) (by decide)
          ?_ q K ha (by change 5 ≤ K; omega) hip
        intro src h
        obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
        have hm := Nat.mod_lt (a+1) (by decide : 0 < 10)
        simp only [SevenColumn.lowDigit] at hv
        omega)
  subst K8
  have step8 : FinalFZeroStep (t-1) H H 0 e7 e8 := ⟨he8,hw8,hmap8,ho8⟩
  have he8' : Canonical (orbit 196 (t-2)) e8 H := by
    simpa only [Nat.sub_sub] using he8
  have hs8 := ng_final_f_zero_fourteen_cases B F hcase7 _ no8
  have hex8 : ∃ D8 E,
      ((D8 = 2 ∧ E = 2) ∨ (D8 = 4 ∧
        (E = 12 ∨ E = 9 ∨ E = 14 ∨ E = 5 ∨ E = 4 ∨ E = 7))) ∧
      wordPrefix (columnSum e8 H) 5 = [2,7,8,D8,E] := by
    rcases hs8 with hs | hs | hs | hs | hs | hs | hs
    · exact ⟨2,2,by omega,hs⟩
    · exact ⟨4,12,by omega,hs⟩
    · exact ⟨4,9,by omega,hs⟩
    · exact ⟨4,14,by omega,hs⟩
    · exact ⟨4,5,by omega,hs⟩
    · exact ⟨4,4,by omega,hs⟩
    · exact ⟨4,7,by omega,hs⟩
  obtain ⟨D8,E,hcase8,hp8⟩ := hex8
  have ht8 := Actual196FiveFamilyFinalFReuse.actual_width_seven_time
    (t-2) H e8 hH he8'
  have hp8four := Actual196FiveFamilyFinalF.first_four_of_five
    (columnSum e8 H) 2 7 8 D8 E hp8
  obtain ⟨e9,J,he9,hJH,hw9,hmap9,ho9⟩ :=
    Actual196NineNineSixteenIncomingModes.actual_two_seven_eight_growing_predecessor
      D8 (t-2) H e8 (by omega) (by omega) he8' hp8four
  let q9 := columnSum e9 J
  have ha9 : Admissible J q9 := canonical_admissible _ _ _ he9
  have hJ : 6 ≤ J := by omega
  have hip9 := (Actual196FiveFamilyFinalF.image_five q9 J H e8 (by omega) hmap9).trans hp8
  obtain ⟨hzero9,htail9⟩ := Actual196FiveFamilyFinalF.growing_five_frame
    2 7 8 D8 E q9 J ha9 (by omega) ho9 hip9
  change q9 0 = 11 at hzero9
  change OverflowTail [7,8,D8,E] (segment q9 1 4) 11 1 1 at htail9
  have hD8 : D8 = 4 := by
    rcases hcase8 with ⟨rfl,rfl⟩ | ⟨hD4,_hE⟩
    · exact False.elim (growing_final_f_zero_two_two_impossible _ htail9)
    · exact hD4
  have hEcases : E = 12 ∨ E = 9 ∨ E = 14 ∨ E = 5 ∨ E = 4 ∨ E = 7 := by omega
  have htail9' : OverflowTail [7,8,4,E] (segment q9 1 4) 11 1 1 := by
    simpa only [hD8] using htail9
  obtain ⟨hEsmall,a,b,c,d,ha,hb,hc,hdbit,hs9⟩ :=
    growing_final_f_zero_two_four_source E hEcases _ htail9'
  have hp9 := Actual196FiveFamilyFinalF.prefix_five_of_tail
    q9 11 (5+9*a) (3+9*b) (1+9*c) (E-1+9*d) hzero9 hs9
  obtain ⟨ha0,hb1⟩ :=
    Actual196FiveFamilyFinalFZeroQBits.actual_eleven_five_three_first_bits
      ((t-2)-1) J a b c d E e9 hJ ha hb hc hdbit hEsmall he9 hp9
  have hp9fixed : wordPrefix q9 5 = [11,5,12,1+9*c,E-1+9*d] := by
    simpa only [ha0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp9
  have hp8fixed : wordPrefix (columnSum e8 H) 5 = [2,7,8,4,E] := by
    simpa only [hD8] using hp8
  have step9 : FinalFZeroStep (t-2) H J 1 e8 e9 := ⟨he9,hw9,hmap9,ho9⟩
  have he9' : Canonical (orbit 196 (t-3)) e9 J := by
    simpa only [Nat.sub_sub] using he9
  exact ⟨e9,J,hd,hp,e7,e8,B,F,E,a,b,c,d,hJH,hJ,hcase7,hEsmall,
    ha,hb,hc,hdbit,ha0,hb1,step7,step8,step9,he9',hp7,hp8fixed,hp9,
    hp9fixed,no7,no8,htail9'⟩

end Actual196FiveFamilyFinalFZeroHistory

#print axioms Actual196FiveFamilyFinalFZeroHistory.actual_final_f_zero_last_block
