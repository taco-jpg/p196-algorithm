import P196.Actual196AZeroPositiveGapExclusion
import P196.Direct196Overflow.ZeroGapAFirstHit
import P196.Direct196Overflow.ALatePrefixExclusion

/-!
A first-hit residual frontier after the late positive nonfull A0 exclusion.
The source index is t; the hypothetical first palindrome is at t+1.
The full-A alternative is removed by the same actual row at t-2.
The two remaining alternatives retain their actual ordinary predecessors.
This does not exclude A11, B11, the no-overflow branch, or earlier times.
-/

namespace Actual196LateOverflowFirstHitFrontier

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
  OverflowCarryNormalization NormalizationBridge CarryHistory
  SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

/-- The full A first-hit alternative reaches the already excluded
actual prefix [14,14,9] two ordinary steps earlier. -/
theorem full_A_first_hit_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m+6))
    (hp : wordPrefix (columnSum d (m+6)) (m+5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  obtain ⟨_hodd,f,hf,_hcarry,hnine,_hvalue⟩ :=
    ZeroGapAFirstHit.first_hit_full_A_nine t m d (by omega) hm hcan hp hfirst
  have h0 : columnSum f (m+5) 0 = 14 := by
    simpa [ZeroGapAFull.nineFourteen] using
      ZeroGapBWhole.prefix_value (columnSum f (m+5)) (m+5)
        (ZeroGapAFull.nineFourteen m) hnine 0 (by omega)
  have h1 : columnSum f (m+5) 1 = 14 := by
    simpa [ZeroGapAFull.nineFourteen] using
      ZeroGapBWhole.prefix_value (columnSum f (m+5)) (m+5)
        (ZeroGapAFull.nineFourteen m) hnine 1 (by omega)
  have h2 : columnSum f (m+5) 2 = 9 := by
    simpa [ZeroGapAFull.nineFourteen, List.replicate_succ] using
      ZeroGapBWhole.prefix_value (columnSum f (m+5)) (m+5)
        (ZeroGapAFull.nineFourteen m) hnine 2 (by omega)
  have hthree : wordPrefix (columnSum f (m+5)) 3 = [14,14,9] := by
    rw [wordPrefix_eq_range_map]
    change [columnSum f (m+5) 0,columnSum f (m+5) 1,
      columnSum f (m+5) 2] = [14,14,9]
    rw [h0,h1,h2]
  exact ALatePrefixExclusion.actual_14149_impossible
    (t-2) (m+5) f (by omega) hf hthree

/-- Only the A11 and B11 families remain in this late overflow first-hit
frontier. Their source values, exact widths and ordinary predecessors are
not replaced by independent compatible prefixes. -/
theorem late_overflow_first_hit_residual (t L : Nat) (d : Nat → Nat)
    (ht : 129 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t+1)))
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    (∃ m, 4 ≤ m ∧ 2*m+10 ≤ L ∧
      wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t-1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 15) ∨
    (∃ m, 4 ≤ m ∧ m+4 ≤ L ∧
      wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t-1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m ∧
        ((L=m+4 ∧ m%2=0) ∨ 2*m+8 ≤ L)) := by
  rcases ZeroGap196Strong.actual_overflow_gap_coverage t L d hcan hc hpal with
    hA | hB
  · obtain ⟨m,b,hm,hb,_hfit,hprefix,e,he,hcarry,hsource,hwidth⟩ := hA
    rcases hb with rfl | rfl
    · have hbad : False := by
        rcases hwidth with ⟨hfull,_hb⟩ | ⟨_hb,hwide⟩ | ⟨hb,_hwide⟩
        · have hcan' : Canonical (orbit 196 t) d (m+6) := by
            simpa only [hfull] using hcan
          have hprefix' : wordPrefix (columnSum d (m+6)) (m+5) =
              ZeroGapA.target m 0 := by
            simpa only [hfull] using hprefix
          exact full_A_first_hit_impossible t m d (by omega) (by omega)
            hcan' hprefix' hfirst
        · exact Actual196AZeroPositiveGapExclusion.actual_A0_positive_gap_impossible
            t L m d ht (by omega) hwide hcan hprefix
        · omega
      exact False.elim hbad
    · have hwide : 2*m+10 ≤ L := by
        rcases hwidth with ⟨_hfull,hb⟩ | ⟨hb,_hwide⟩ | ⟨_hb,hwide⟩
        · omega
        · omega
        · exact hwide
      have hsource' : wordPrefix (columnSum e L) (m+5) =
          ZeroGapA.source m 15 := by
        rcases hsource with ⟨hb,_hs⟩ | ⟨_hb,hs⟩
        · omega
        · exact hs
      exact Or.inl ⟨m,hm,hwide,hprefix,e,he,hcarry,hsource'⟩
  · exact Or.inr hB

end Actual196LateOverflowFirstHitFrontier

#print axioms Actual196LateOverflowFirstHitFrontier.full_A_first_hit_impossible
#print axioms Actual196LateOverflowFirstHitFrontier.late_overflow_first_hit_residual
