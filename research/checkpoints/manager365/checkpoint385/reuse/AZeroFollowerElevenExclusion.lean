import P196.Direct196Overflow.FirstHitTwoTailFrontier
import P196.Direct196Overflow.AZeroElevenTailActual

/-!
Eliminate the entire follower11 alternative of the original A first-hit
frontier at every permitted width. The SAME canonical D/E/F rows supply
both full physical maps. The B alternative remains exactly unchanged.
All dependencies and these new endpoints require their actual native
verification before this research source is accepted.
-/
namespace Direct196Overflow.AZeroFollowerElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem tail_values
    (q : Nat → Nat) (m a0 a1 a2 b0 b1 : Nat)
    (hp : wordPrefix q (m+5) =
      [a0,a1,a2] ++ List.replicate m 0 ++ [b0,b1]) :
    q (m+3) = b0 ∧ q (m+4) = b1 := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m+5)
      ([a0,a1,a2] ++ List.replicate m 0 ++ [b0,b1]) hp (m+3) (by omega)
    have he :
        ([a0,a1,a2] ++ List.replicate m 0 ++ [b0,b1]).getD (m+3) 0 = b0 := by
      change (List.replicate m 0 ++ [b0,b1]).getD m 0 = b0
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m+5)
      ([a0,a1,a2] ++ List.replicate m 0 ++ [b0,b1]) hp (m+4) (by omega)
    have he :
        ([a0,a1,a2] ++ List.replicate m 0 ++ [b0,b1]).getD (m+4) 0 = b1 := by
      change (List.replicate m 0 ++ [b0,b1]).getD (m+1) 0 = b1
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m+1-m=1 by omega]
      simp
    exact hv.trans he

/-- Reuse representation_next and canonical uniqueness for the already
selected actual rows. No alternative physical history is introduced. -/
private theorem selected_previous_columns (t K L : Nat)
    (e d : Nat → Nat) (ht : 0 < t)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hd : Canonical (orbit 196 t) d L) :
    ∀ i, i < L →
      nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t-1)) e (columnSum e K) K
      he (fun _ _ => rfl)
  change Canonical (orbit 196 ((t-1)+1)) f
    (nextWidth (columnSum e K) K) at hnext
  rw [show (t-1)+1=t by omega] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L-1-i) (by omega)]

/-- The complete F/E/D prefix data of the follower11 branch is physically
impossible. This uses no bound on m and no first-hit or binary-word premise. -/
theorem physical_eleven_follower_impossible
    (L m : Nat) (f e d : Nat → Nat)
    (hL : 2*m+13 ≤ L)
    (hf : Admissible (L-1) f) (he : Admissible L e)
    (hfg : carry f (L-1) = 1) (heg : carry e L = 0)
    (hpf : wordPrefix f (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,9])
    (hpe : wordPrefix e (m+5) = ZeroGapA.source m 15)
    (hpd : wordPrefix d (m+5) = ZeroGapA.target m 11)
    (hfe : ∀ j, j < L → nextColumns f (L-1) j = e j)
    (hed : ∀ j, j < L → nextColumns e L j = d j) : False := by
  obtain ⟨hf0,hf1⟩ := tail_values f m 14 14 0 5 9
    (by simpa only [ZeroGapASecond.join] using hpf)
  obtain ⟨he0,he1⟩ := tail_values e m 5 10 5 5 15
    (by simpa only [ZeroGapA.source] using hpe)
  obtain ⟨_,hd1⟩ := tail_values d m 11 0 11 11 11
    (by simpa only [ZeroGapA.target] using hpd)
  apply AZeroElevenTailActual.physical_five_nine_tail_impossible
    f e (L-1) L (m+3) hf he (by omega) (by omega) hfg heg
  · intro j hj
    exact hfe j (by omega)
  · exact hf0
  · simpa only [show m+3+1=m+4 by omega] using hf1
  · exact he0
  · simpa only [show m+3+1=m+4 by omega] using he1
  · simpa only [show m+3+1=m+4 by omega] using
      (hed (m+4) (by omega)).trans hd1

def ZeroFollowerFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ b = 0 ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧
            2 * m + 13 ≤ L) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapASecond.join [14,14,0] m 0 [5,9] ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)

/-- Strengthen the original frontier without changing any witness,
prefix, growth flag, width condition or B-branch field. -/
theorem two_tail_frontier_zero_follower
    (t L : Nat) (d : Nat → Nat) (ht : 2 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfront : FirstHitTwoTailFrontier.TwoTailFrontier t L d) :
    ZeroFollowerFrontier t L d := by
  unfold ZeroFollowerFrontier
  rcases hfront with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    have hz : b = 0 := by
      rcases hb with hz | hb11
      · exact hz
      · rcases hrows with ⟨hb0,_,_,_,_⟩ | ⟨_,hpe,_,hpf,hL⟩
        · omega
        · have hpd : wordPrefix (columnSum d L) (m+5) =
              ZeroGapA.target m 11 := by
            simpa only [hb11] using hprefix
          have hfe := selected_previous_columns (t-1) (L-1) L f e
            (by omega) (by simpa only [Nat.sub_sub,Nat.reduceAdd] using hf) he
          have hed := selected_previous_columns t L L e d (by omega) he hcan
          exact False.elim (physical_eleven_follower_impossible
            L m (columnSum f (L-1)) (columnSum e L) (columnSum d L)
            hL (NormalizationBridge.canonical_admissible _ _ _ hf)
            (NormalizationBridge.canonical_admissible _ _ _ he)
            hcf hce hpf hpe hpd hfe hed)
    exact Or.inl ⟨m,b,hm,hz,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩
  · exact Or.inr hB

/-- All-time196 first-hit consequence, reusing the accepted Clock105
bound and original all-time two-tail frontier. No Finite110 premise is added. -/
theorem actual_first_hit_overflow_zero_follower_frontier
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ZeroFollowerFrontier t L d := by
  have ht := FirstHitClock105.palindrome_successor_late t hpal
  exact two_tail_frontier_zero_follower t L d (by omega) hcan
    (FirstHitTwoTailFrontier.actual_first_hit_overflow_two_tail_frontier_all_times
      t L d hcan hc hfirst hpal)

#print axioms physical_eleven_follower_impossible
#print axioms two_tail_frontier_zero_follower
#print axioms actual_first_hit_overflow_zero_follower_frontier
end Direct196Overflow.AZeroFollowerElevenExclusion
