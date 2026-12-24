import P196.Direct196Overflow.AZeroEvenOverflowEleven
import P196.Direct196Overflow.AZeroOddNextElevenMiddle
import P196.Direct196Overflow.AZeroTailHistory
import P196.Direct196Overflow.AZeroEvenFirstHit

/-!
The follower-eleven next boundary retains one actual H/G/F/E/D history.
Its original E coefficient15 and reflected G carry1 are explicit.
Only the existing physical middle theorems are composed here; no scalar
classification, finite query, or independent carry choice is repeated.
-/
namespace Direct196Overflow.AZeroOddNextElevenFirstHit
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

/-- The complete maps retain the SAME rows and actual high G carry. -/
theorem same_odd_eleven_boundary_impossible
    (h g f e d : Nat → Nat) (k : Nat)
    (hk : 4 ≤ k)
    (hah : Admissible (2 * k) h)
    (hag : Admissible (2 * k + 1) g)
    (haf : Admissible (2 * k + 1) f)
    (hae : Admissible (2 * k + 2) e)
    (hch : DecimalDigits.carry h (2 * k) = 1)
    (hcg : DecimalDigits.carry g (2 * k + 1) = 0)
    (hcf : DecimalDigits.carry f (2 * k + 1) = 1)
    (hce : DecimalDigits.carry e (2 * k + 2) = 0)
    (hhg : ∀ i, i < 2 * k + 1 → nextColumns h (2 * k) i = g i)
    (hgf : ∀ i, i < 2 * k + 1 → nextColumns g (2 * k + 1) i = f i)
    (hfe : ∀ i, i < 2 * k + 2 → nextColumns f (2 * k + 1) i = e i)
    (hed : ∀ i, i < 2 * k + 2 → nextColumns e (2 * k + 2) i = d i)
    (hhb : h (k - 2) = 7 ∨ h (k - 2) = 16)
    (hhlo : DecimalDigits.carry h (k - 2) = 1)
    (hglo : DecimalDigits.carry g (k - 1) = 0)
    (hghi : DecimalDigits.carry g (k + 2) = 1)
    (hfa : f (k - 3) = 5) (hfb : f (k - 2) = 9)
    (he15 : e (k - 2) = 15)
    (hbinary : d k = 0 ∨ d k = 11) : False := by
  obtain ⟨u,hu,hnear,hcenter⟩ :=
    AZeroEvenOverflowEleven.overflow_eleven_tail_middle_shift
      h g k (by omega) hah hch hhg hhb hhlo
  obtain ⟨hhigh,hn,hm⟩ :=
    AZeroOddNextElevenMiddle.nongrowth_middle_images
      g f k u (by omega) hag hcg hgf hnear hcenter hglo hghi
  exact AZeroOddNextElevenMiddle.binary_odd_middle_impossible
    f e d k u hk hu haf hae hcf hce hfe hed hfa hfb hn hm hhigh he15 hbinary

private theorem eleven_tail_values (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9]) :
    q (m + 3) = 5 ∧ q (m + 4) = 9 := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,9]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,9]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [5,9]).getD (m + 4) 0 = 9 := by
      change (List.replicate m 0 ++ [5,9]).getD (m + 1) 0 = 9
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- The original follower-eleven width2m+14 boundary is inconsistent
with its SAME E follower15 and binary D centre. No earlier-palindrome
premise is needed for this local actual-history contradiction. -/
theorem actual_eleven_next_boundary_impossible
    (t m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 6) + 2))
    (he : Canonical (orbit 196 (t - 1)) e (2 * (m + 6) + 2))
    (hf : Canonical (orbit 196 (t - 2)) f (2 * (m + 6) + 1))
    (hce : DecimalDigits.carry (columnSum e (2 * (m + 6) + 2))
      (2 * (m + 6) + 2) = 0)
    (hcf : DecimalDigits.carry (columnSum f (2 * (m + 6) + 1))
      (2 * (m + 6) + 1) = 1)
    (hrow : wordPrefix (columnSum f (2 * (m + 6) + 1)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (he15 : columnSum e (2 * (m + 6) + 2) (m + 4) = 15)
    (hbinary : ∀ i, i < 2 * (m + 6) + 2 →
      columnSum d (2 * (m + 6) + 2) i = 0 ∨
      columnSum d (2 * (m + 6) + 2) i = 11) : False := by
  let k := m + 6
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hfit : m + 6 ≤ 2 * k + 1 := by dsimp [k]; omega
  have hK : (2 * k + 1) - 1 = 2 * k := by omega
  have jm3 : k - 3 = m + 3 := by dsimp [k]; omega
  have jm4 : k - 2 = m + 4 := by dsimp [k]; omega
  have jm5 : k - 1 = m + 5 := by dsimp [k]; omega
  have inc : (m + 3) + 1 = m + 4 := by omega
  have highidx : (2 * k + 1) - 1 - (m + 4) = k + 2 := by dsimp [k]; omega
  have tf : 102 ≤ t - 2 := by omega
  have tfe : (t - 2) + 1 = t - 1 := by omega
  have ted : (t - 1) + 1 = t := by omega
  let qF := columnSum f (2 * k + 1)
  let qE := columnSum e (2 * k + 2)
  let qD := columnSum d (2 * k + 2)
  change Canonical (orbit 196 t) d (2 * k + 2) at hcan
  change Canonical (orbit 196 (t - 1)) e (2 * k + 2) at he
  change Canonical (orbit 196 (t - 2)) f (2 * k + 1) at hf
  change DecimalDigits.carry qF (2 * k + 1) = 1 at hcf
  change DecimalDigits.carry qE (2 * k + 2) = 0 at hce
  change wordPrefix qF (m + 5) =
    ZeroGapASecond.join [14,14,0] m 0 [5,9] at hrow
  change qE (m + 4) = 15 at he15
  change ∀ i, i < 2 * k + 2 → qD i = 0 ∨ qD i = 11 at hbinary
  have hhist := AZeroTailHistory.actual_eleven_tail_history
    (t - 2) (2 * k + 1) m f tf hfit hf hrow
  rw [hK] at hhist
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,
    _,hhlo,_,_,_,_,hglow,_,_,hghigh,hHfirst,hHalt⟩ := hhist
  let qG := columnSum g (2 * k + 1)
  let qH := columnSum h (2 * k)
  change DecimalDigits.carry qG (2 * k + 1) = 0 at hcg
  change DecimalDigits.carry qH (2 * k) = 1 at hch
  change ∀ i, i < 2 * k + 1 → nextColumns qG (2 * k + 1) i = qF i at hgf
  change ∀ i, i < 2 * k + 1 → nextColumns qH (2 * k) i = qG i at hhg
  change DecimalDigits.carry qG (m + 5) = 0 at hglow
  change DecimalDigits.carry qG ((2 * k + 1) - 1 - (m + 4)) = 1 at hghigh
  change DecimalDigits.carry qH (m + 3) = 1 at hhlo
  change qH (m + 3) = 11 at hHfirst
  have hHb : qH (k - 2) = 7 ∨ qH (k - 2) = 16 := by
    rw [jm4]
    rcases hHalt with hseven | hsixteen
    · exact Or.inl hseven.1
    · exact Or.inr hsixteen.1
  have hHlow : DecimalDigits.carry qH (k - 2) = 1 := by
    have hnext : DecimalDigits.carry qH ((m + 3) + 1) = 1 := by
      change (qH (m + 3) + DecimalDigits.carry qH (m + 3)) / 10 = 1
      rw [hHfirst,hhlo]
    simpa only [inc,jm4] using hnext
  have hGhigh : DecimalDigits.carry qG (k + 2) = 1 := by
    simpa only [highidx] using hghigh
  have hGlow : DecimalDigits.carry qG (k - 1) = 0 := by
    simpa only [jm5] using hglow
  obtain ⟨hfa,hfb⟩ := eleven_tail_values qF m hrow
  have hfa' : qF (k - 3) = 5 := by simpa only [jm3] using hfa
  have hfb' : qF (k - 2) = 9 := by simpa only [jm4] using hfb
  have he15' : qE (k - 2) = 15 := by simpa only [jm4] using he15
  have heStep : Canonical (orbit 196 ((t - 2) + 1)) e (2 * k + 2) := by
    simpa only [tfe] using he
  have hdStep : Canonical (orbit 196 ((t - 1) + 1)) d (2 * k + 2) := by
    simpa only [ted] using hcan
  have hfe : ∀ i, i < 2 * k + 2 →
      nextColumns qF (2 * k + 1) i = qE i :=
    AZeroEvenFirstHit.canonical_step_columns
      (t - 2) (2 * k + 1) (2 * k + 2) f e hf heStep
  have hed : ∀ i, i < 2 * k + 2 →
      nextColumns qE (2 * k + 2) i = qD i :=
    AZeroEvenFirstHit.canonical_step_columns
      (t - 1) (2 * k + 2) (2 * k + 2) e d he hdStep
  exact same_odd_eleven_boundary_impossible qH qG qF qE qD k hk
    (canonical_admissible _ _ _ hh)
    (canonical_admissible _ _ _ hg)
    (canonical_admissible _ _ _ hf)
    (canonical_admissible _ _ _ he)
    hch hcg hcf hce hhg hgf hfe hed hHb hHlow hGlow hGhigh hfa' hfb' he15'
    (hbinary k (by omega))

/-- Retain the original actual D/E/F and E follower15 while increasing
the follower-eleven width lower bound from2m+14 to2m+15. -/
theorem actual_eleven_follower_fifteen_width
    (t L m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1)
    (hrow : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsElevenSurvivors m)
    (he15 : columnSum e L (m + 4) = 15)
    (hbase : 2 * m + 14 ≤ L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    2 * m + 15 ≤ L := by
  by_cases hlarge : 2 * m + 15 ≤ L
  · exact hlarge
  · exfalso
    have hL : L = 2 * (m + 6) + 2 := by omega
    have hK : L - 1 = 2 * (m + 6) + 1 := by omega
    have hrows := hrow
    rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at hrows
    have hfrow : wordPrefix (columnSum f (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
      simpa only [List.mem_singleton] using hrows
    have hd' : Canonical (orbit 196 t) d (2 * (m + 6) + 2) := by
      simpa only [hL] using hcan
    have he' : Canonical (orbit 196 (t - 1)) e (2 * (m + 6) + 2) := by
      simpa only [hL] using he
    have hf' : Canonical (orbit 196 (t - 2)) f (2 * (m + 6) + 1) := by
      simpa only [hK] using hf
    have hce' : DecimalDigits.carry (columnSum e (2 * (m + 6) + 2))
        (2 * (m + 6) + 2) = 0 := by
      simpa only [hL] using hce
    have hcf' : DecimalDigits.carry (columnSum f (2 * (m + 6) + 1))
        (2 * (m + 6) + 1) = 1 := by
      simpa only [hK] using hcf
    have hrow' : wordPrefix (columnSum f (2 * (m + 6) + 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,9] := by
      simpa only [hK] using hfrow
    have he15' : columnSum e (2 * (m + 6) + 2) (m + 4) = 15 := by
      simpa only [hL] using he15
    have hpalStep : Palindrome (step (value d L)) := by
      rw [hcan.2.2.2]
      exact hpal
    have hbinary : ∀ i, i < L → columnSum d L i = 0 ∨ columnSum d L i = 11 :=
      ((DecimalDigits.step_palindrome_iff_overflow d L hcan.1
        hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
    have hbinary' : ∀ i, i < 2 * (m + 6) + 2 →
        columnSum d (2 * (m + 6) + 2) i = 0 ∨
        columnSum d (2 * (m + 6) + 2) i = 11 := by
      simpa only [hL] using hbinary
    exact actual_eleven_next_boundary_impossible t m d e f ht
      hd' he' hf' hce' hcf' hrow' he15' hbinary'

#print axioms same_odd_eleven_boundary_impossible
#print axioms actual_eleven_next_boundary_impossible
#print axioms actual_eleven_follower_fifteen_width
end Direct196Overflow.AZeroOddNextElevenFirstHit
