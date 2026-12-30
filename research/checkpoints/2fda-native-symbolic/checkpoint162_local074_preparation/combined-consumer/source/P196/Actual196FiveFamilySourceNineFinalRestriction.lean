import P196.Actual196FiveFamilySourceNineGrowingExclusion
import P196.Actual196SourceNineZeroBitsOriginalHistory

/-!
The two supplied-history restrictions meet on the SAME original fixed-S row.
The strongest current source-nine consumer is called once; its own incoming
witness is used for the growing contradiction. The complete terminal zero-bit
continuation, original record and source-fourteen alternative remain.
This is a composition-only source. Its unexecuted dependencies stay explicit.
-/
namespace Actual196FiveFamilySourceNineGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn Agent124.FastPred
open Actual196TwoFourteenOuterOneZero
open Actual196SourceNineZeroBitsOriginalHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem fixed_s_source_nine_final_restriction
    (t L : Nat) (d R T U V W Q : Nat → Nat) (K H a b z : Nat)
    (history : FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z) :
    FiveFamilyFixedSSixPredecessors t L d R T U V W Q K H a b z ∧
      ∃ e I, Canonical (orbit 196 (t-7)) e I ∧ I = H ∧
        nextWidth (columnSum e I) I = H ∧
        (∀ r, r < H → nextColumns (columnSum e I) I r = columnSum Q H r) ∧
        DecimalDigits.carry (columnSum e I) I = 0 ∧
        NoOverflow [9,9,10,2+9*a,4+9*b] (wordPrefix (columnSum e I) 5) 0 0 ∧
        ((wordPrefix (columnSum e I) 5 = [4,9,15,5*a,12+4*b-10*a] ∧
            SourceNineZeroBitsOriginalContinuation (t-7) I a b e ∧ a = 0 ∧ b = 0) ∨
          wordPrefix (columnSum e I) 5 = [4,14,14,10+5*a,11+5*b-10*a]) := by
  obtain ⟨_old,e,I,he,hIH,hw,hmap,ho,hno,hcases⟩ :=
    five_family_fixed_s_q_source_nine_zero_bits_growing_history
      t L d R T U V W Q K H a b z history
  subst I
  refine ⟨history,e,H,he,rfl,hw,hmap,ho,hno,?_⟩
  rcases hcases with ⟨hpNine,hincoming⟩ | hpFourteen
  · have hab : a = 0 ∧ b = 0 := by
      have hsecond := source_nine_zero_bits_original_preserves_second_bit
        (t-7) H a b e hincoming
      rcases hsecond.2 with ⟨_sameBits,J,M,hJ,_hwJ,hmapJ,hmodeCases⟩
      rcases hmodeCases with hgrowing | hnongrowing
      · rcases hgrowing with
          ⟨hmodeJ,ha1,hb1,hM,_htail,n,_zn,hn,_hzn,hprefixJ,_hterminal⟩
        have hJ8 : Canonical (orbit 196 (t-8)) J M := by
          simpa only [Nat.sub_sub,Nat.reduceAdd] using hJ
        have hprefixI : wordPrefix (columnSum e H) 5 = [4,9,15,5,6] := by
          simpa only [ha1,hb1,Nat.mul_one,Nat.reduceAdd,Nat.reduceSub] using hpNine
        exact False.elim (fixed_s_source_nine_growing_impossible
          t L d R T U V W Q K H a b z history e J M n
          he hJ8 hM ha1 hb1 hn hmap ho hprefixI hmapJ hmodeJ hprefixJ)
      · exact ⟨hnongrowing.2.1,hnongrowing.2.2.1⟩
    exact Or.inl ⟨hpNine,hincoming,hab.1,hab.2⟩
  · exact Or.inr hpFourteen

#print axioms fixed_s_source_nine_final_restriction

end Actual196FiveFamilySourceNineGrowing
