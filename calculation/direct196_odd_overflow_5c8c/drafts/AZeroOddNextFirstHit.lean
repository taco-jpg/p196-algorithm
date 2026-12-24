import P196.Direct196Overflow.AZeroEvenOverflowMiddle
import P196.Direct196Overflow.AZeroOddNextMiddle
import P196.Direct196Overflow.AZeroTailHistory
import P196.Direct196Overflow.AZeroEvenFirstHit
import P196.Direct196Overflow.EvenPrefixWidth

/-!
The follower-zero D boundary2m+14 has an earlier palindromic F on the
SAME history. This consumes the existing exact H/G tail selector and
the two new middle lemmas; no independent rows or carry ports are chosen.
-/
namespace Direct196Overflow.AZeroOddNextFirstHit
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

theorem same_odd_boundary_inner_even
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
    (hhb : h (k - 2) = 0 ∨ h (k - 2) = 9)
    (hhlo : DecimalDigits.carry h (k - 2) = 1)
    (hghi : DecimalDigits.carry g (k + 2) = 0)
    (hglo : DecimalDigits.carry g (k - 1) = 0)
    (hfa : f (k - 3) = 14) (hfb : f (k - 2) = 14)
    (hbinary : d k = 0 ∨ d k = 11) :
    f (k - 1) % 2 = 0 ∧ f k % 2 = 0 := by
  obtain ⟨hv,hw⟩ := AZeroEvenOverflowMiddle.overflow_zero_tail_middle_double
    h g k (by omega) hah hag hch hhg hhb hhlo hghi
  obtain ⟨hn,hm⟩ := AZeroOddNextMiddle.nongrowth_middle_images
    g f k (g (k - 1)) (by omega) hag hcg hgf hv rfl hw hglo
  exact (AZeroOddNextMiddle.binary_odd_middle_even
    f e d k (g (k - 1)) hk hv haf hae hcf hce hfe hed hfa hfb hn hm hbinary).2

private theorem prefix_fourteens_even (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14]) :
    q 0 = 14 ∧ (∀ i, i < m + 5 → q i % 2 = 0) ∧
      q (m + 3) = 14 ∧ q (m + 4) = 14 := by
  have hp' : wordPrefix q (m + 5) = ZeroGapAFull.zeroFourteen m := by
    simpa [ZeroGapASecond.join,ZeroGapAFull.zeroFourteen,
      List.replicate_succ] using hp
  have hlen : (ZeroGapAFull.zeroFourteen m).length = m + 5 := by
    simp only [ZeroGapAFull.zeroFourteen,List.length_cons,
      List.length_append,List.length_replicate,List.length_nil]
    omega
  have hlist : ∀ v ∈ ZeroGapAFull.zeroFourteen m, v % 2 = 0 := by
    intro v hv
    simp only [ZeroGapAFull.zeroFourteen,List.mem_cons,List.mem_append,
      List.mem_replicate,List.not_mem_nil,or_false] at hv
    omega
  have hev : ∀ i, i < m + 5 → q i % 2 = 0 := by
    intro i hi
    have hiw : i < (ZeroGapAFull.zeroFourteen m).length := by omega
    have hv : (ZeroGapAFull.zeroFourteen m)[i] % 2 = 0 :=
      hlist _ (List.mem_of_getElem (rfl :
        (ZeroGapAFull.zeroFourteen m)[i] = (ZeroGapAFull.zeroFourteen m)[i]))
    have hr := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapAFull.zeroFourteen m) hp' i hi
    rw [hr]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hiw] using hv
  have h0 : q 0 = 14 := by
    simpa [ZeroGapAFull.zeroFourteen] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapAFull.zeroFourteen m) hp' 0 (by omega)
  have hA : q (m + 3) = 14 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [14,14]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [14,14]).getD (m + 3) 0 = 14 := by
      change (List.replicate m 0 ++ [14,14]).getD m 0 = 14
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  have hB : q (m + 4) = 14 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [14,14]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [14,14]).getD (m + 4) 0 = 14 := by
      change (List.replicate m 0 ++ [14,14]).getD (m + 1) 0 = 14
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he
  exact ⟨h0,hev,hA,hB⟩

/-- The original width2m+14 follower-zero candidate has a forbidden
earlier palindrome at the SAME second-predecessor time. -/
theorem actual_zero_next_boundary_impossible
    (t m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * (m + 6) + 2))
    (he : Canonical (orbit 196 (t - 1)) e (2 * (m + 6) + 2))
    (hf : Canonical (orbit 196 (t - 2)) f (2 * (m + 6) + 1))
    (hce : DecimalDigits.carry (columnSum e (2 * (m + 6) + 2))
      (2 * (m + 6) + 2) = 0)
    (hcf : DecimalDigits.carry (columnSum f (2 * (m + 6) + 1))
      (2 * (m + 6) + 1) = 1)
    (hrow : wordPrefix (columnSum f (2 * (m + 6) + 1)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14])
    (hbinary : ∀ i, i < 2 * (m + 6) + 2 →
      columnSum d (2 * (m + 6) + 2) i = 0 ∨
      columnSum d (2 * (m + 6) + 2) i = 11)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  let k := m + 6
  have hk : 4 ≤ k := by dsimp [k]; omega
  have hfit : m + 6 ≤ 2 * k + 1 := by dsimp [k]; omega
  have hK : (2 * k + 1) - 1 = 2 * k := by omega
  have jm3 : k - 3 = m + 3 := by dsimp [k]; omega
  have jm4 : k - 2 = m + 4 := by dsimp [k]; omega
  have jm5 : k - 1 = m + 5 := by dsimp [k]; omega
  have inc : (m + 3) + 1 = m + 4 := by omega
  have highidx : (2 * k + 1) - 1 - (m + 4) = k + 2 := by dsimp [k]; omega
  have inneridx : ∀ i, i < k → ¬ i < m + 5 → i = k - 1 := by
    intro i hi hn
    dsimp [k] at *
    omega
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
    ZeroGapASecond.join [14,14,0] m 0 [14,14] at hrow
  change ∀ i, i < 2 * k + 2 → qD i = 0 ∨ qD i = 11 at hbinary
  have hhist := AZeroTailHistory.actual_zero_tail_history
    (t - 2) (2 * k + 1) m 14 14 f tf hfit hf hrow (Or.inr rfl) (Or.inr rfl)
  rw [hK] at hhist
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,_,_,_,_,
    _,_,hglow,_,_,hghigh,_,hhlo,hHfirst,hHalt⟩ := hhist
  let qG := columnSum g (2 * k + 1)
  let qH := columnSum h (2 * k)
  change DecimalDigits.carry qG (2 * k + 1) = 0 at hcg
  change DecimalDigits.carry qH (2 * k) = 1 at hch
  change ∀ i, i < 2 * k + 1 → nextColumns qG (2 * k + 1) i = qF i at hgf
  change ∀ i, i < 2 * k + 1 → nextColumns qH (2 * k) i = qG i at hhg
  change DecimalDigits.carry qG (m + 5) = 0 at hglow
  change DecimalDigits.carry qG ((2 * k + 1) - 1 - (m + 4)) = 0 at hghigh
  change DecimalDigits.carry qH (m + 3) = 1 at hhlo
  change qH (m + 3) = 16 at hHfirst
  have hHb : qH (k - 2) = 0 ∨ qH (k - 2) = 9 := by
    rw [jm4]
    rcases hHalt with hzero | hnine
    · exact Or.inl hzero.1
    · exact Or.inr hnine.1
  have hHlow : DecimalDigits.carry qH (k - 2) = 1 := by
    have hnext : DecimalDigits.carry qH ((m + 3) + 1) = 1 := by
      change (qH (m + 3) + DecimalDigits.carry qH (m + 3)) / 10 = 1
      rw [hHfirst,hhlo]
    simpa only [inc,jm4] using hnext
  have hGhigh : DecimalDigits.carry qG (k + 2) = 0 := by
    simpa only [highidx] using hghigh
  have hGlow : DecimalDigits.carry qG (k - 1) = 0 := by
    simpa only [jm5] using hglow
  obtain ⟨hf0,hpref,hfa,hfb⟩ := prefix_fourteens_even qF m hrow
  have hfa' : qF (k - 3) = 14 := by simpa only [jm3] using hfa
  have hfb' : qF (k - 2) = 14 := by simpa only [jm4] using hfb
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
  obtain ⟨hnearEven,_⟩ := same_odd_boundary_inner_even qH qG qF qE qD k hk
    (canonical_admissible _ _ _ hh)
    (canonical_admissible _ _ _ hg)
    (canonical_admissible _ _ _ hf)
    (canonical_admissible _ _ _ he)
    hch hcg hcf hce hhg hgf hfe hed hHb hHlow hGhigh hGlow hfa' hfb'
    (hbinary k (by omega))
  have hEven : ∀ i, i < k → qF i % 2 = 0 := by
    intro i hi
    by_cases hp : i < m + 5
    · exact hpref i hp
    · rw [inneridx i hi hp]
      exact hnearEven
  have hwidth := EvenPrefixWidth.actual_nonpal_even_prefix_width
    (t - 2) (2 * k + 1) k f (by omega) hf
    (hfirst (t - 2) (by omega)) (by change 10 < qF 0; omega) hEven
  omega

/-- The remaining follower-zero row gains another original current-width
bound. The canonical rows supplied by the first-hit frontier remain fixed. -/
theorem actual_zero_follower_fifteen_width
    (t L m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hcf : DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1)
    (hrow : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m)
    (hbase : 2 * m + 14 ≤ L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    2 * m + 15 ≤ L := by
  by_cases hlarge : 2 * m + 15 ≤ L
  · exact hlarge
  · exfalso
    have hL : L = 2 * (m + 6) + 2 := by omega
    have hK : L - 1 = 2 * (m + 6) + 1 := by omega
    have hfit : m + 6 ≤ L - 1 := by omega
    have hfrow := AZeroFollowerZero.actual_zero_survivor_unique
      (t - 2) (L - 1) m f (by omega) hfit hf hrow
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
        ZeroGapASecond.join [14,14,0] m 0 [14,14] := by
      simpa only [hK] using hfrow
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
    exact actual_zero_next_boundary_impossible t m d e f ht
      hd' he' hf' hce' hcf' hrow' hbinary' hfirst

#print axioms same_odd_boundary_inner_even
#print axioms actual_zero_next_boundary_impossible
#print axioms actual_zero_follower_fifteen_width
end Direct196Overflow.AZeroOddNextFirstHit
