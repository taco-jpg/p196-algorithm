import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure

/-!
Necessary predecessor structure from the actual 9,9,10,9...9,4 prefix.
Every carry belongs to the same finite source. This checkpoint is source-only.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure

open DecimalDigits FoldedDecimal
open ZeroGapSevenEightGrowthPredecessorStructure

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem outer_nine_source (A a h : Nat)
    (hA : A ≤ 18) (hh : h ≤ 1)
    (he : 9+10*a = A+1) (htop : 1 = (A+h)/10) :
    A = 18 ∧ a = 1 := by omega

private theorem initial_nine_ten_source (B C b h i z : Nat)
    (hB : B ≤ 18) (hC : C ≤ 18)
    (hh : h ≤ 1) (hi : i ≤ 1) (hz : z ≤ 1)
    (hb : b = (B+1)/10) (hback : h = (B+i)/10)
    (hiback : i = (C+z)/10)
    (he1 : (B+1)%10+(18+h)%10 = 9)
    (he2 : (C+b)%10+(B+i)%10 = 10) :
    B = 0 ∧ b = 0 ∧ h = 0 ∧ C = 9 ∧ i = 1 ∧ z = 1 := by
  have hcases : h = 0 ∨ h = 1 := by omega
  rcases hcases with hh0 | hh1
  · have hB0 : B = 0 := by omega
    have hb0 : b = 0 := by omega
    have hi1 : i = 1 := by omega
    have hC9 : C = 9 := by
      rw [hB0, hb0, hi1] at he2
      omega
    have hz1 : z = 1 := by
      rw [hi1, hC9] at hiback
      omega
    exact ⟨hB0, hb0, hh0, hC9, hi1, hz1⟩
  · have hB9 : B = 9 := by omega
    have hi1 : i = 1 := by omega
    have hb1 : b = 1 := by omega
    omega

private theorem nine_continuation (A z : Nat)
    (hA : A ≤ 18) (hz : z ≤ 1)
    (he : A%10 = 9) (hh : 1 = (A+z)/10) :
    A = 9 ∧ z = 1 := by omega

private theorem four_exit (A z : Nat)
    (hA : A ≤ 18) (hz : z ≤ 1)
    (he : A%10 = 4) (hh : 1 = (A+z)/10) :
    A = 14 := by omega

private theorem interior_emission (p : Nat → Nat) (L i : Nat)
    (ha : Admissible L p) (hc : carry p L = 1)
    (hi0 : 0 < i) (hi : i < L) :
    nextColumns p L i =
      (p i+carry p i)%10+(p (i-1)+carry p (L-i))%10 := by
  have hm : L-i < L := by omega
  have hr : L-1-(L-i) = i-1 := by omega
  have hs := ha.2.2.2.1 (L-i) hm
  rw [hr] at hs
  have he := folded_emission_overflow p L i hi hc
  simpa only [extended, hm, if_pos, DecimalDigits.output, hs] using he

private theorem initial_source (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hc : carry p L = 1) (hL : 3 ≤ L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 10) :
    p 0 = 18 ∧ p 1 = 0 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 0 ∧ carry p 3 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧
    carry p (L-3) = 1 := by
  have cb := carry_bounded p L ha.2.2.1
  have hraw := next_column_overflow_outer p L ha.1 hc
  rw [h0] at hraw
  have htop : 1 = (p 0+carry p (L-1))/10 := by
    simpa only [Nat.sub_zero, hc] using
      (folded_carry_transition p L 0 ha.1 ha.2.2.2.1).2
  obtain ⟨hp0, hc1⟩ := outer_nine_source (p 0) (carry p 1)
    (carry p (L-1)) (ha.2.2.1 0 ha.1)
    (cb (L-1) (Nat.sub_le _ _)) hraw htop
  have e1 := (interior_emission p L 1 ha hc (by decide) (by omega)).symm.trans h1
  have e2 := (interior_emission p L 2 ha hc (by decide) (by omega)).symm.trans h2
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have hb1 : carry p (L-1) = (p 1+carry p (L-2))/10 := by
    simpa only [ix1] using
      (folded_carry_transition p L 1 (by omega) ha.2.2.2.1).2
  have hb2 : carry p (L-2) = (p 2+carry p (L-3))/10 := by
    simpa only [ix2] using
      (folded_carry_transition p L 2 (by omega) ha.2.2.2.1).2
  have hl2 : carry p 2 = (p 1+1)/10 := by
    change (p 1+carry p 1)/10 = (p 1+1)/10
    rw [hc1]
  obtain ⟨hp1, hc2, hh1, hp2, hh2, hh3⟩ :=
    initial_nine_ten_source (p 1) (p 2) (carry p 2)
      (carry p (L-1)) (carry p (L-2)) (carry p (L-3))
      (ha.2.2.1 1 (by omega)) (ha.2.2.1 2 (by omega))
      (cb (L-1) (Nat.sub_le _ _)) (cb (L-2) (Nat.sub_le _ _))
      (cb (L-3) (Nat.sub_le _ _)) hl2 hb1 hb2
      (by simpa only [Nat.reduceSub, hp0, hc1] using e1)
      (by simpa only [Nat.reduceSub] using e2)
  have hc3 : carry p 3 = 0 := by
    change (p 2+carry p 2)/10 = 0
    rw [hp2, hc2]
  exact ⟨hp0, hp1, hp2, hc1, hc2, hc3, hh1, hh2, hh3⟩

def NinePrefixPredecessorState (p : Nat → Nat) (L i : Nat) : Prop :=
  p (i-1) = 9 ∧ carry p i = 0 ∧ carry p (L-i) = 1

private theorem advance_nine_state (p : Nat → Nat) (L i : Nat)
    (ha : Admissible L p) (hc : carry p L = 1)
    (hi0 : 0 < i) (hi : i < L)
    (hs : NinePrefixPredecessorState p L i)
    (he : nextColumns p L i = 9) :
    NinePrefixPredecessorState p L (i+1) := by
  have hem := (interior_emission p L i ha hc hi0 hi).symm.trans he
  have hm : p i%10 = 9 := by
    simpa only [hs.1, hs.2.1, hs.2.2, Nat.add_zero] using hem
  have ix : L-1-i = L-(i+1) := by omega
  have hb : 1 = (p i+carry p (L-(i+1)))/10 := by
    simpa only [hs.2.2, ix] using
      (folded_carry_transition p L i hi ha.2.2.2.1).2
  obtain ⟨hpi, hhi⟩ := nine_continuation (p i) (carry p (L-(i+1)))
    (ha.2.2.1 i hi)
    (carry_bounded p L ha.2.2.1 _ (Nat.sub_le _ _)) hm hb
  have hlo : carry p (i+1) = 0 := by
    change (p i+carry p i)/10 = 0
    rw [hpi, hs.2.1]
  exact ⟨by simpa only [Nat.add_sub_cancel] using hpi, hlo, hhi⟩

/-- The complete actual nine prefix pulls back to a rigid left source
strip and its two actual carry boundaries. The four exit forces14. -/
theorem growth_predecessor_nine_prefix_four_entry
    (p : Nat → Nat) (L j : Nat) (ha : Admissible L p)
    (hc : carry p L = 1) (hj0 : 3 ≤ j) (hj : j+1 < L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hfour : nextColumns p L j = 4) :
    p 0 = 18 ∧ p 1 = 0 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧
    (∀ i, 3 ≤ i → i ≤ j → NinePrefixPredecessorState p L i) ∧
    p j = 14 ∧ carry p (j+1) = 1 := by
  obtain ⟨hp0, hp1, hp2, hc1, hc2, hc3, hh1, hh2, hh3⟩ :=
    initial_source p L ha hc (by omega) h0 h1 h2
  have hbase : NinePrefixPredecessorState p L 3 :=
    ⟨by simpa only [Nat.reduceSub] using hp2, hc3, hh3⟩
  have hall : ∀ n, 3 ≤ n → n ≤ j → NinePrefixPredecessorState p L n := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro hn hjn
      by_cases heq : n+1 = 3
      · simpa only [heq] using hbase
      · have hn3 : 3 ≤ n := by omega
        have hstate := ih hn3 (by omega)
        exact advance_nine_state p L n ha hc (by omega) (by omega)
          hstate (hpre n hn3 (by omega))
  have hstate := hall j hj0 (Nat.le_refl _)
  have hem := (interior_emission p L j ha hc (by omega) (by omega)).symm.trans hfour
  have hm : p j%10 = 4 := by
    simpa only [hstate.1, hstate.2.1, hstate.2.2, Nat.add_zero] using hem
  have ix : L-1-j = L-(j+1) := by omega
  have hb : 1 = (p j+carry p (L-(j+1)))/10 := by
    simpa only [hstate.2.2, ix] using
      (folded_carry_transition p L j (by omega) ha.2.2.2.1).2
  have hpj := four_exit (p j) (carry p (L-(j+1)))
    (ha.2.2.1 j (by omega))
    (carry_bounded p L ha.2.2.1 _ (Nat.sub_le _ _)) hm hb
  have hnext : carry p (j+1) = 1 := by
    change (p j+carry p j)/10 = 1
    rw [hpj, hstate.2.1]
  exact ⟨hp0, hp1, hp2, hc1, hc2, hh1, hh2, hall, hpj, hnext⟩


/-- The necessary r=6 branch, retaining the complete original regular
precursor predicate and its literal reflected cuts and outer tie. -/
def SixPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  RegularElevenPrecursor p L s ∧
    p s = 4+9*carry p (s+1) ∧
    p (s+1) = 1+9*carry p (s+2) ∧
    p (s+2) = 8+9*carry p (s+3) ∧
    p (s+3) = 5+9*carry p (s+4) ∧
    p (s+4) = 6 ∧ carry p (s+5) = 0

private theorem eight_after_fourteen (B a z h u : Nat)
    (hB : B ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1)
    (hh : h ≤ 1) (hu : u ≤ 1)
    (halow : a = (B+1)/10) (hzback : z = (B+h)/10)
    (hem : (B+1)%10+(14+z)%10 = 8+9*u) :
    u = 0 ∧ B = 3+9*a ∧ z = a := by
  have hacases : a = 0 ∨ a = 1 := by omega
  have hzcases : z = 0 ∨ z = 1 := by omega
  rcases hacases with rfl | rfl <;>
    rcases hzcases with rfl | rfl <;> omega

private theorem rigid_delayed_output_contradiction (a m z : Nat)
    (ha : a = 0) (hm : m = 1) (hz : z = 7)
    (he : z = (3+9*a+m)%10) : False := by
  omega

private theorem exceptional_delayed_output_contradiction (a m z : Nat)
    (ha : a ≤ 1) (hm : m = 1)
    (he : z = (3+9*a+m)%10) (houter : a+z = 2) : False := by
  have hacases : a = 0 ∨ a = 1 := by omega
  rcases hacases with ha0 | ha1 <;> omega

private theorem regular_delayed_output_forces_six (r a b m z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hm : m = b)
    (he : z = (3+9*a+m)%10)
    (houter : r+a+z = 9+b) : r = 6 := by
  have hacases : a = 0 ∨ a = 1 := by omega
  have hbcases : b = 0 ∨ b = 1 := by omega
  rcases hacases with ha0 | ha1 <;>
    rcases hbcases with hb0 | hb1 <;> omega

private theorem delayed_prefix_selects_six
    (p : Nat → Nat) (L s t c : Nat)
    (ha : carry p s ≤ 1) (hb : carry p (s+1) ≤ 1)
    (houtput : extended p L (s+9) =
      (3+9*carry p s+carry p (s+9))%10)
    (hshape :
      (t = 1 ∧ c = 0 ∧ RigidSixteenPrecursor p L s) ∨
      (t = 0 ∧ c = 1 ∧
        (RegularElevenPrecursor p L s ∨ ExceptionalElevenPrecursor p L s))) :
    t = 0 ∧ c = 1 ∧ SixPrecursor p L s := by
  rcases hshape with ⟨_, _, hrigid⟩ | ⟨ht0, hc1, hregular | hexceptional⟩
  · obtain ⟨_, _, _, _, _, ha0, _, _, _, _, _, _, _, _, hm1, hz7⟩ := hrigid
    exact False.elim (rigid_delayed_output_contradiction
      (carry p s) (carry p (s+9)) (extended p L (s+9))
      ha0 hm1 hz7 houtput)
  · have hkeep := hregular
    obtain ⟨r, hr2, hr7, hA, hB, hC, hD, hZ,
      hmb, hld, hie, hhf, hparity, houter⟩ := hregular
    have hr6 := regular_delayed_output_forces_six
      r (carry p s) (carry p (s+1)) (carry p (s+9))
      (extended p L (s+9)) ha hb hmb houtput houter
    have hg0 : carry p (s+5) = 0 := by
      simpa only [hr6] using hparity.symm
    refine ⟨ht0, hc1, hkeep, ?_, ?_, ?_, ?_, ?_, hg0⟩
    · simpa only [hr6] using hA
    · simpa only [hr6] using hB
    · simpa only [hr6] using hC
    · simpa only [hr6] using hD
    · simpa only [hr6, hg0, Nat.mul_zero, Nat.add_zero] using hZ
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hm1, houter⟩ := hexceptional
    exact False.elim (exceptional_delayed_output_contradiction
      (carry p s) (carry p (s+9)) (extended p L (s+9))
      ha hm1 houtput houter)


private theorem f8_source_offset (j i : Nat) (hi : i ≤ 11) :
    j+i < 2*j+13 := by omega

private theorem f8_target_offset (j i : Nat) (hi : i ≤ 7) :
    j+i < 2*j+14 := by omega

private theorem f8_target_small (j i : Nat) (hi : i ≤ 2) :
    i < 2*j+14 := by omega

private theorem f8_target_before (j i : Nat) (hi : i < j) :
    i < 2*j+14 := by omega

private theorem f8_back_index (j : Nat) :
    2*j+13-1-(j+1) = 2*j+13-(j+2) := by omega

private theorem f8_delayed_indices (j : Nat) :
    (j+2)+9 < 2*j+13 ∧
      2*j+13-1-((j+2)+9) = j+1 := by omega

private theorem f8_window_reindex (j : Nat) :
    4 ≤ j+6 ∧
    2*(j+6)+1 = 2*j+13 ∧ 2*(j+6)+2 = 2*j+14 ∧
    (j+6)-4 = j+2 ∧ (j+6)-3 = j+3 ∧
    (j+6)-2 = j+4 ∧ (j+6)-1 = j+5 ∧
    (j+6)+1 = j+7 := by omega

private theorem actual_f8_delayed_output
    (p : Nat → Nat) (j : Nat) (ha : Admissible (2*j+13) p)
    (hB : p (j+1) = 3+9*carry p (j+2)) :
    extended p (2*j+13) ((j+2)+9) =
      (3+9*carry p (j+2)+carry p ((j+2)+9))%10 := by
  obtain ⟨hin, hmirror⟩ := f8_delayed_indices j
  have hs := ha.2.2.2.1 ((j+2)+9) hin
  rw [hmirror] at hs
  simp only [extended, hin, if_true, DecimalDigits.output, hs, hB]


/-- The complete actual F8 target prefix and correlated seventh-boundary
suffix select the ordinary r=6 growth-precursor family. The complete
finite target is the SAME q throughout; no predecessor is manufactured. -/
theorem physical_growth_f8_seventh_prefix_predecessor
    (p q : Nat → Nat) (j : Nat) (hj0 : 3 ≤ j)
    (ha : Admissible (2*j+13) p)
    (hc : carry p (2*j+13) = 1)
    (hnext : ∀ i, i < 2*j+14 → nextColumns p (2*j+13) i = q i)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → q i = 9)
    (hfour : q j = 4)
    (height : q (j+1) = 8+9*carry q (j+2))
    (hfirst : q (j+2) = 7+9*carry q (j+3))
    (hfive : q (j+3) = 5)
    (hnine : q (j+4) = 9)
    (hthirteen : q (j+5) = 13)
    (hcentre : q (j+6) = 2+9*carry q (j+7)) :
    q (j+1) = 8 ∧
    carry q (j+2) = 0 ∧ carry q (j+3) = 0 ∧ carry q (j+7) = 1 ∧
    p j = 14 ∧ p (j+1) = 3+9*carry p (j+2) ∧
    SixPrecursor p (2*j+13) (j+2) := by
  have hwidth : nextWidth p (2*j+13) = 2*j+14 := by
    simp only [nextWidth, hc, show (1 : Nat) ≠ 0 from by decide, if_false]
  have haq' : Admissible (2*j+14) (nextColumns p (2*j+13)) := by
    simpa only [hwidth] using NormalizationBridge.admissible_next p (2*j+13) ha
  have haq : Admissible (2*j+14) q :=
    NormalizationBridge.admissible_congr (2*j+14)
      (nextColumns p (2*j+13)) q haq' hnext
  obtain ⟨_, _, _, _, _, _, _, _, hpj, hlo⟩ :=
    growth_predecessor_nine_prefix_four_entry p (2*j+13) j ha hc hj0
      (f8_source_offset j 1 (by decide))
      ((hnext 0 (f8_target_small j 0 (by decide))).trans h0)
      ((hnext 1 (f8_target_small j 1 (by decide))).trans h1)
      ((hnext 2 (f8_target_small j 2 (by decide))).trans h2)
      (fun i hi3 hij => (hnext i (f8_target_before j i hij)).trans (hpre i hi3 hij))
      ((hnext j (f8_target_offset j 0 (by decide))).trans hfour)
  have hlo2 : carry p (j+2) = (p (j+1)+1)/10 := by
    change (p (j+1)+carry p (j+1))/10 = (p (j+1)+1)/10
    rw [hlo]
  have hback :
      carry p (2*j+13-(j+1)) =
        (p (j+1)+carry p (2*j+13-(j+2)))/10 := by
    simpa only [f8_back_index j] using
      (folded_carry_transition p (2*j+13) (j+1)
        (f8_source_offset j 1 (by decide)) ha.2.2.2.1).2
  have he := (interior_emission p (2*j+13) (j+1) ha hc
    (Nat.succ_pos j) (f8_source_offset j 1 (by decide))).symm.trans
      ((hnext (j+1) (f8_target_offset j 1 (by decide))).trans height)
  obtain ⟨hu0, hBform, _⟩ := eight_after_fourteen
    (p (j+1)) (carry p (j+2)) (carry p (2*j+13-(j+1)))
    (carry p (2*j+13-(j+2))) (carry q (j+2))
    (ha.2.2.1 (j+1) (f8_source_offset j 1 (by decide)))
    (carry_bounded p (2*j+13) ha.2.2.1 (j+2)
      (Nat.le_of_lt (f8_source_offset j 2 (by decide))))
    (carry_bounded p (2*j+13) ha.2.2.1 _ (Nat.sub_le _ _))
    (carry_bounded p (2*j+13) ha.2.2.1 _ (Nat.sub_le _ _))
    (carry_bounded q (2*j+14) haq.2.2.1 (j+2)
      (Nat.le_of_lt (f8_target_offset j 2 (by decide))))
    hlo2 hback
    (by simpa only [Nat.add_sub_cancel, hpj, hlo] using he)
  have hq8 : q (j+1) = 8 := by
    simpa only [hu0, Nat.mul_zero, Nat.add_zero] using height
  obtain ⟨hk, hsourceWidth, htargetWidth, hs, ht, hi2, hi3, hcIndex⟩ :=
    f8_window_reindex j
  have hstructure := physical_growth_correlated_suffix_predecessor_structure
    p q (j+6) hk
    (by simpa only [hsourceWidth] using ha)
    (by simpa only [hsourceWidth] using hc)
    (by simpa only [hsourceWidth, htargetWidth] using hnext)
    (by simpa only [hs, ht] using hfirst)
    (by simpa only [ht] using hfive)
    (by simpa only [hi2] using hnine)
    (by simpa only [hi3] using hthirteen)
    (by simpa only [hcIndex] using hcentre)
  have hshape :
      (carry q (j+3) = 1 ∧ carry q (j+7) = 0 ∧
        RigidSixteenPrecursor p (2*j+13) (j+2)) ∨
      (carry q (j+3) = 0 ∧ carry q (j+7) = 1 ∧
        (RegularElevenPrecursor p (2*j+13) (j+2) ∨
          ExceptionalElevenPrecursor p (2*j+13) (j+2))) := by
    simpa only [GrowthPredecessorSupport, hsourceWidth, hs, ht, hcIndex]
      using hstructure.2
  obtain ⟨ht0, hc1, hsix⟩ := delayed_prefix_selects_six
    p (2*j+13) (j+2) (carry q (j+3)) (carry q (j+7))
    (carry_bounded p (2*j+13) ha.2.2.1 (j+2)
      (Nat.le_of_lt (f8_source_offset j 2 (by decide))))
    (carry_bounded p (2*j+13) ha.2.2.1 (j+3)
      (Nat.le_of_lt (f8_source_offset j 3 (by decide))))
    (actual_f8_delayed_output p j ha hBform) hshape
  exact ⟨hq8, hu0, ht0, hc1, hpj, hBform, hsix⟩

#print axioms growth_predecessor_nine_prefix_four_entry
#print axioms physical_growth_f8_seventh_prefix_predecessor

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure
