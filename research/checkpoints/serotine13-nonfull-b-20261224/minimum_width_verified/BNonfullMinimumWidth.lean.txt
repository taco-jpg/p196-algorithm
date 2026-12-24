import P196Research13.BNonfullSuffix
import P196.Direct196Overflow.BFifthActual
import P196.Direct196Overflow.ZeroGapBThirdActual
import P196.Direct196Overflow.FirstHitNonfullCoverage
import P196.Direct196Overflow.ZeroGapASecondActual

/-! The shortest nonfull B target cannot occur on the actual196 orbit.
The forward grammar is coupled to the same three actual physical paths.
Its reflected grammar component is an algebraic edge reversal, not an
independently chosen physical suffix. Both overflow centres and the final
nongrowth centre are retained from those complete canonical rows. -/
namespace P196Research13.BNonfullMinimumWidth

open Direct196Overflow
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent107.FoldedTransducer
open RegularInverse
open ZeroGapBFull (Edge)
open P196Research13.BNonfullSuffixNumeric (suffixFirst suffixLast)

set_option autoImplicit false
set_option Elab.async false

private def physical (k : Nat) (q0 q1 q2 : Nat → Nat)
    (i : Nat) (l : ZeroGapBSecond.State) : BTwoOverflowObstruction.State where
  first := actualState (2 * k) q0 i
  second := actualState (2 * k + 1) q1 i
  third := actualState (2 * k + 2) q2 i
  left := l
  right := BTwoOverflowObstruction.reflect l

/-- This is a symmetry of the four-state grammar, not a physical witness. -/
private theorem edge_reflect (s r : ZeroGapBSecond.State) (a : Nat)
    (he : Edge s a r) :
    Edge (BTwoOverflowObstruction.reflect r) a
      (BTwoOverflowObstruction.reflect s) := by
  cases s <;> cases r <;>
    simp_all [Edge, ZeroGapBSecond.edges, BTwoOverflowObstruction.reflect]

/-- Necessity adapter using the original physical transition and emission
theorems. This exposes the same-row binding needed by the new suffix proof. -/
private theorem raw_actual_step (k : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (ha0 : Admissible (2 * k) q0)
    (ha1 : Admissible (2 * k + 1) q1)
    (ha2 : Admissible (2 * k + 2) q2)
    (hg0 : DecimalDigits.carry q0 (2 * k) = 1)
    (hg1 : DecimalDigits.carry q1 (2 * k + 1) = 1)
    (hg2 : DecimalDigits.carry q2 (2 * k + 2) = 0)
    (h01 : ∀ i, i < 2 * k + 1 → nextColumns q0 (2 * k) i = q1 i)
    (h12 : ∀ i, i < 2 * k + 2 → nextColumns q1 (2 * k + 1) i = q2 i)
    (h23 : ∀ i, i < 2 * k + 2 → nextColumns q2 (2 * k + 2) i = q3 i)
    (i : Nat) (hi : i < k) :
    BTwoOverflowObstruction.RawStep (q0 i) (q3 i)
      (actualState (2 * k) q0 i) (actualState (2 * k + 1) q1 i)
      (actualState (2 * k + 2) q2 i)
      (actualState (2 * k) q0 (i + 1))
      (actualState (2 * k + 1) q1 (i + 1))
      (actualState (2 * k + 2) q2 (i + 1)) := by
  have ht0 := actual_transition (2 * k) q0 ha0 i (by omega)
  have ht1 := actual_transition (2 * k + 1) q1 ha1 i (by omega)
  have ht2 := actual_transition (2 * k + 2) q2 ha2 i (by omega)
  have he0 : emit (actualState (2 * k) q0 i) (q0 i)
      (actualState (2 * k) q0 (i + 1)).high = q1 i :=
    (actual_emit_overflow (2 * k) q0 i (by omega) hg0).trans (h01 i (by omega))
  have he1 : emit (actualState (2 * k + 1) q1 i) (q1 i)
      (actualState (2 * k + 1) q1 (i + 1)).high = q2 i :=
    (actual_emit_overflow (2 * k + 1) q1 i (by omega) hg1).trans (h12 i (by omega))
  have he2 : emit (actualState (2 * k + 2) q2 i) (q2 i)
      (actualState (2 * k + 2) q2 (i + 1)).high = q3 i :=
    (actual_emit_no_overflow (2 * k + 2) q2 i (by omega)
      ha2.2.2.2.1 hg2).trans (h23 i (by omega))
  unfold BTwoOverflowObstruction.RawStep
  rw [he0, he1, he2]
  exact ⟨ht0,ht1,ht2,rfl⟩

/-- Traverse exactly the m ordinary grammar letters. The two final suffix
letters remain tied to the original physical columns at the end. -/
private theorem good_through_language (k : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (hraw : ∀ i, i < k →
      BTwoOverflowObstruction.RawStep (q0 i) (q3 i)
        (actualState (2 * k) q0 i) (actualState (2 * k + 1) q1 i)
        (actualState (2 * k + 2) q2 i)
        (actualState (2 * k) q0 (i + 1))
        (actualState (2 * k + 1) q1 (i + 1))
        (actualState (2 * k + 2) q2 (i + 1)))
    (m i : Nat) (hi : i + m < k)
    (s : ZeroGapBSecond.State) (w : List Nat)
    (hw : w ∈ ZeroGapBSecond.language m s)
    (hgood : BTwoOverflowObstruction.Good (physical k q0 q1 q2 i s))
    (hletters : ∀ j, j < m + 2 → w.getD j 0 = q3 (i + j)) :
    ∃ z : ZeroGapBSecond.State,
      BTwoOverflowObstruction.Good (physical k q0 q1 q2 (i + m) z) ∧
      q3 (i + m) = suffixFirst z ∧
      q3 (i + m + 1) = suffixLast z := by
  induction m generalizing i s w with
  | zero =>
      change w ∈ [ZeroGapBSecond.suffix s] at hw
      have hw' := List.mem_singleton.mp hw
      subst w
      have h0 := hletters 0 (by omega)
      have h1 := hletters 1 (by omega)
      have hs0 : (ZeroGapBSecond.suffix s).getD 0 0 = suffixFirst s := by
        cases s <;> rfl
      have hs1 : (ZeroGapBSecond.suffix s).getD 1 0 = suffixLast s := by
        cases s <;> rfl
      rw [hs0] at h0
      rw [hs1] at h1
      exact ⟨s,by simpa only [Nat.add_zero] using hgood,
        by simpa only [Nat.add_zero] using h0.symm,
        by simpa only [Nat.add_zero] using h1.symm⟩
  | succ m ih =>
      change w ∈ (ZeroGapBSecond.edges s).flatMap
        (fun e => (ZeroGapBSecond.language m e.2).map (fun v => e.1 :: v)) at hw
      obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp hw
      rcases e with ⟨a,r⟩
      obtain ⟨tail,htail,hw⟩ := List.mem_map.mp hw
      subst w
      have hy := hletters 0 (by omega)
      change a = q3 (i + 0) at hy
      simp only [Nat.add_zero] at hy
      have hforward : Edge s (q3 i) r := by
        simpa only [hy] using he
      have hstep : BTwoOverflowObstruction.Step
          (physical k q0 q1 q2 i s) (q0 i)
          (physical k q0 q1 q2 (i + 1) r) := by
        exact ⟨q3 i,hraw i (by omega),hforward,
          edge_reflect s r (q3 i) hforward⟩
      have hgood' := BTwoOverflowObstruction.good_step
        (physical k q0 q1 q2 i s) (physical k q0 q1 q2 (i + 1) r)
        (q0 i) hgood hstep
      have hletters' : ∀ j, j < m + 2 → tail.getD j 0 = q3 ((i + 1) + j) := by
        intro j hj
        have h := hletters (j + 1) (by omega)
        change tail.getD j 0 = q3 (i + (j + 1)) at h
        simpa only [show i + (j + 1) = (i + 1) + j by omega] using h
      obtain ⟨z,hz,hfirst,hlast⟩ := ih (i + 1) (by omega) r tail htail hgood' hletters'
      have heq : i + (m + 1) = (i + 1) + m := by omega
      exact ⟨z,by simpa only [heq] using hz,
        by simpa only [heq] using hfirst,by simpa only [heq] using hlast⟩

/-- The original three-step history cannot reach a B prefix ending exactly
at the centre of a target of length 2m+8. No arbitrary completion is used. -/
theorem three_step_minimum_impossible (k m : Nat) (q0 q1 q2 q3 : Nat → Nat)
    (hk : k = m + 3)
    (ha0 : Admissible (2 * k) q0)
    (ha1 : Admissible (2 * k + 1) q1)
    (ha2 : Admissible (2 * k + 2) q2)
    (hg0 : DecimalDigits.carry q0 (2 * k) = 1)
    (hg1 : DecimalDigits.carry q1 (2 * k + 1) = 1)
    (hg2 : DecimalDigits.carry q2 (2 * k + 2) = 0)
    (h01 : ∀ i, i < 2 * k + 1 → nextColumns q0 (2 * k) i = q1 i)
    (h12 : ∀ i, i < 2 * k + 2 → nextColumns q1 (2 * k + 1) i = q2 i)
    (h23 : ∀ i, i < 2 * k + 2 → nextColumns q2 (2 * k + 2) i = q3 i)
    (w : List Nat) (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (hword : wordPrefix q3 (m + 4) = 2 :: 17 :: w) : False := by
  have hraw := raw_actual_step k q0 q1 q2 q3 ha0 ha1 ha2
    hg0 hg1 hg2 h01 h12 h23
  have hinit0 : actualState (2 * k) q0 0 = initial 1 := by
    rw [actual_initial (2 * k) q0 ha0,hg0]
  have hinit1 : actualState (2 * k + 1) q1 0 = initial 1 := by
    rw [actual_initial (2 * k + 1) q1 ha1,hg1]
  have hinit2 : actualState (2 * k + 2) q2 0 = initial 0 := by
    rw [actual_initial (2 * k + 2) q2 ha2,hg2]
  have hv0 : q3 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q3 (m + 4) (2 :: 17 :: w) hword 0 (by omega)
  have hv1 : q3 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q3 (m + 4) (2 :: 17 :: w) hword 1 (by omega)
  have hraw0 := hraw 0 (by omega)
  rw [hinit0,hinit1,hinit2,hv0] at hraw0
  have hraw1 := hraw 1 (by omega)
  rw [hv1] at hraw1
  have hprefix : BTwoOverflowObstruction.PrefixTwo
      (physical k q0 q1 q2 2 ZeroGapBSecond.State.s11) := by
    exact ⟨rfl,rfl,q0 0,q0 1,actualState (2 * k) q0 1,
      actualState (2 * k + 1) q1 1,actualState (2 * k + 2) q2 1,hraw0,hraw1⟩
  have hgood2 := BTwoOverflowObstruction.prefix_two_good
    (physical k q0 q1 q2 2 ZeroGapBSecond.State.s11) hprefix
  have hletters : ∀ j, j < m + 2 → w.getD j 0 = q3 (2 + j) := by
    intro j hj
    have h := ZeroGapBWhole.prefix_value q3 (m + 4) (2 :: 17 :: w)
      hword (j + 2) (by omega)
    change q3 (j + 2) = w.getD j 0 at h
    simpa only [Nat.add_comm] using h.symm
  obtain ⟨z,hgood,hfirst,hlastSuffix⟩ :=
    good_through_language k q0 q1 q2 q3 hraw m 2 (by omega)
      ZeroGapBSecond.State.s11 w hw hgood2 hletters
  rw [show 2 + m = k - 1 by omega] at hgood hfirst hlastSuffix
  rw [show k - 1 + 1 = k by omega] at hlastSuffix
  have hlastRaw := hraw (k - 1) (by omega)
  rw [hfirst,show k - 1 + 1 = k by omega] at hlastRaw
  have ht0 : Agent107.FoldedTransducer.Terminal (actualState (2 * k) q0 k) none := by
    simpa only [inputCenter,show (2 * k) / 2 = k by omega,
      show (2 * k) % 2 = 0 by omega,if_true] using actual_terminal (2 * k) q0 ha0
  have hcentre : q1 k = 2 * (actualState (2 * k) q0 k).delay.toNat := by
    rw [← h01 k (by omega)]
    simpa only [actualState,hg0,Nat.one_ne_zero,if_false,Int.toNat,
      show 2 * k - k = k by omega] using even_center_overflow q0 k hg0
  have ht1 : Agent107.FoldedTransducer.Terminal
      (actualState (2 * k + 1) q1 k)
      (some (2 * (actualState (2 * k) q0 k).delay.toNat)) := by
    have h := actual_terminal (2 * k + 1) q1 ha1
    simpa only [inputCenter,show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1) % 2 = 1 by omega,Nat.one_ne_zero,if_false,hcentre] using h
  have hlast : q2 k = BTwoOverflowObstruction.lastInput
      (actualState (2 * k) q0 k) (actualState (2 * k + 1) q1 k) := by
    have h := odd_center_overflow q1 k hg1
    rw [h12 k (by omega),hcentre] at h
    simpa only [BTwoOverflowObstruction.lastInput,actualState,
      hg0,hg1,Nat.one_ne_zero,if_false,Int.toNat,
      show 2 * k - k = k by omega,
      show 2 * k + 1 - k = k + 1 by omega] using h
  have hlaststep := actual_transition (2 * k + 2) q2 ha2 k (by omega)
  rw [hlast] at hlaststep
  have ht2 : Agent107.FoldedTransducer.Terminal
      (actualState (2 * k + 2) q2 (k + 1)) none := by
    simpa only [inputCenter,show (2 * k + 2) / 2 = k + 1 by omega,
      show (2 * k + 2) % 2 = 0 by omega,if_true] using
      actual_terminal (2 * k + 2) q2 ha2
  have hlastemit : emit (actualState (2 * k + 2) q2 k)
      (BTwoOverflowObstruction.lastInput
        (actualState (2 * k) q0 k) (actualState (2 * k + 1) q1 k))
      (actualState (2 * k + 2) q2 (k + 1)).high = suffixLast z := by
    rw [← hlast]
    exact ((actual_emit_no_overflow (2 * k + 2) q2 k (by omega)
      ha2.2.2.2.1 hg2).trans (h23 k (by omega))).trans hlastSuffix
  exact BNonfullSuffix.good_no_suffix_terminal
    (physical k q0 q1 q2 (k - 1) z) (q0 (k - 1))
    (actualState (2 * k) q0 k) (actualState (2 * k + 1) q1 k)
    (actualState (2 * k + 2) q2 k) hgood hlastRaw ht0 ht1
    (actualState (2 * k + 2) q2 (k + 1)) hlaststep ht2 hlastemit

/-- The original canonical196 orbit cannot have a B target of the minimum
nonfull width 2m+8. All four relevant earlier complete rows remain on the
same ordinary clock t-5,t-4,t-3,t-2. -/
theorem actual_minimum_width_impossible (t m b : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 8))
    (hb : b = 0 ∨ b = 11)
    (hp : wordPrefix (columnSum d (2 * m + 8)) (m + 4) = ZeroGapB.target m b) :
    False := by
  obtain ⟨_,e,f,_,hf,_,_,_,hlang,_⟩ :=
    ZeroGapBSecondActual.previous_two_B_prefixes t (2 * m + 8) m b d
      (by omega) hcan hb (by omega) hp
  obtain ⟨w,hw,hword⟩ := hlang
  have hfront := ZeroGapBThirdActual.language_head
    (columnSum f (2 * m + 8)) m w (by omega) hw hword
  obtain ⟨g,K,hg,hW,hcolsGF⟩ :=
    ZeroGapASecondActual.previous_columns (t - 2) (2 * m + 8) f (by omega) hf
  rw [show (t - 2) - 1 = t - 3 by omega] at hg
  let qg := columnSum g K
  change nextWidth qg K = 2 * m + 8 at hW
  change ∀ i, i < 2 * m + 8 →
    nextColumns qg K i = columnSum f (2 * m + 8) i at hcolsGF
  have hag : Admissible K qg := canonical_admissible _ _ _ hg
  have hfit : 3 ≤ nextWidth qg K := by omega
  have hproject := Agent124.PrefixK.projectK_congr 3
    (nextColumns qg K) (columnSum f (2 * m + 8)) (2 * m + 8) hcolsGF
  have hprefix : wordPrefix (nextColumns qg K) 3 =
      wordPrefix (columnSum f (2 * m + 8)) 3 := by
    simpa only [Agent124.PrefixK.projectK_long 3 (nextColumns qg K)
      (2 * m + 8) (by omega),
      Agent124.PrefixK.projectK_long 3 (columnSum f (2 * m + 8))
        (2 * m + 8) (by omega)] using hproject
  obtain ⟨hcg,hpg⟩ :=
    ZeroGapBThirdActual.actual_pair_image qg K hag hfit (hprefix.trans hfront)
  have hK : K = 2 * m + 8 := by simpa [nextWidth,hcg] using hW
  subst K
  change DecimalDigits.carry (columnSum g (2 * m + 8)) (2 * m + 8) = 0 at hcg
  change wordPrefix (columnSum g (2 * m + 8)) 3 = [1,8,17] at hpg
  change ∀ i, i < 2 * m + 8 → nextColumns (columnSum g (2 * m + 8))
    (2 * m + 8) i = columnSum f (2 * m + 8) i at hcolsGF
  obtain ⟨e4,he4,_,hc4,hp4,_,_,_,hcols4⟩ :=
    BFourthActual.previous_one_eight_seventeen (t - 3) (2 * m + 8) g
      (by omega) (by omega) hg hpg
  rw [show (t - 3) - 1 = t - 4 by omega] at he4
  obtain ⟨e5,he5,_,hc5,_,_,hcols5⟩ :=
    BFifthActual.late_previous_ten_seven_nine (t - 4) (2 * m + 8 - 1) e4
      (by omega) (by omega) he4 hp4
  rw [show (t - 4) - 1 = t - 5 by omega] at he5
  let k := m + 3
  have hwidth0 : (2 * m + 8 - 1) - 1 = 2 * k := by dsimp only [k]; omega
  have hwidth1 : 2 * m + 8 - 1 = 2 * k + 1 := by dsimp only [k]; omega
  have hwidth2 : 2 * m + 8 = 2 * k + 2 := by dsimp only [k]; omega
  rw [hwidth0] at he5 hc5 hcols5
  rw [hwidth1] at he4 hc4 hcols4 hcols5
  rw [hwidth2] at hf hg hcg hcolsGF hword hcols4
  exact three_step_minimum_impossible k m
    (columnSum e5 (2 * k)) (columnSum e4 (2 * k + 1))
    (columnSum g (2 * k + 2)) (columnSum f (2 * k + 2)) rfl
    (canonical_admissible _ _ _ he5) (canonical_admissible _ _ _ he4)
    (canonical_admissible _ _ _ hg) hc5 hc4 hcg hcols5 hcols4 hcolsGF w hw hword

/-- A late actual nonfull B branch has a strictly larger width than the
previous minimum. The complete-word alternative is outside this premise. -/
theorem actual_nonfull_width_strict (t L m b : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hwidth : 2 * m + 8 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    2 * m + 8 < L := by
  by_cases heq : L = 2 * m + 8
  · subst L
    exact False.elim (actual_minimum_width_impossible t m b d ht hm hcan hb hp)
  · omega

/-- The original first-hit overflowing coverage, with the nonfull B width
bound sharpened by the new SAME-history centre obstruction. -/
theorem actual_first_hit_overflow_stricter_coverage (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
         (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 9 ≤ L) := by
  rcases FirstHitNonfullCoverage.actual_first_hit_overflow_nonfull_coverage
      t L d ht hcan hc hfirst hpal with hA | hB
  · exact Or.inl hA
  · obtain ⟨m,hm,hfit,hprefix,e,he,hce,hsource,hwide⟩ := hB
    have hstrict := actual_nonfull_width_strict t L m 11 d ht hm hcan
      (Or.inr rfl) hwide hprefix
    exact Or.inr ⟨m,hm,hfit,hprefix,e,he,hce,hsource,by omega⟩

#print axioms three_step_minimum_impossible
#print axioms actual_minimum_width_impossible
#print axioms actual_nonfull_width_strict
#print axioms actual_first_hit_overflow_stricter_coverage

end P196Research13.BNonfullMinimumWidth
