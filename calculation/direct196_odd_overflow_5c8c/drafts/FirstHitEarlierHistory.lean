import P196.Direct196Overflow.FirstHitUniformFrontier
import P196.Direct196Overflow.AZeroRunActual
import P196.Direct196Overflow.AZeroFirstMove
import P196.Direct196Overflow.AZeroHoldFourth
import P196.Direct196Overflow.Finite110

/-!
Compose the existing A first-hit frontier with its earlier actual history.
Every row is canonical for the original orbit of196. All consecutive
finite-column identities are retained. The B alternative is unchanged.
The existing finite110 result is used only as a theorem, without another
finite trajectory computation.
-/
namespace Direct196Overflow.FirstHitEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

private theorem take_prefix (q : Nat → Nat) (k j : Nat) (hj : j ≤ k) :
    (wordPrefix q k).take j = wordPrefix q j := by
  simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
    Nat.min_eq_left hj]

/-- Project the common front of the existing four/one survivor rows. -/
private theorem survivor_zero_prefix (q : Nat → Nat) (m : Nat)
    (hm : wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsZeroSurvivors m ∨
      wordPrefix q (m + 5) ∈ ASecondZeroSurvivors.rowsElevenSurvivors m) :
    wordPrefix q (m + 3) = [14,14] ++ List.replicate (m + 1) 0 := by
  have hrow : ∃ tail : List Nat,
      wordPrefix q (m + 5) = ZeroGapASecond.join [14,14,0] m 0 tail := by
    rcases hm with hz | he
    · rw [(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hz
      obtain ⟨tail,_,h⟩ := List.mem_map.mp hz
      exact ⟨tail,h.symm⟩
    · rw [(ASecondZeroSurvivors.zero_survivors_explicit m).2] at he
      exact ⟨[5,9],by simpa only [List.mem_singleton] using he⟩
  obtain ⟨tail,hrow⟩ := hrow
  have htake := congrArg (fun w : List Nat => w.take (m + 3)) hrow
  rw [take_prefix q (m + 5) (m + 3) (by omega)] at htake
  simpa [ZeroGapASecond.join,List.take_append,List.replicate_succ] using htake

/-- Thin transport of the existing representation_next result to two
already selected canonical rows. The normalization proof is reused. -/
private theorem selected_previous_columns (t K L : Nat)
    (e d : Nat → Nat) (ht : 0 < t)
    (he : Canonical (orbit 196 (t - 1)) e K)
    (hd : Canonical (orbit 196 t) d L) :
    nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L →
        nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t - 1)) e (columnSum e K) K
      he (fun _ _ => rfl)
  change Canonical (orbit 196 ((t - 1) + 1)) f
    (nextWidth (columnSum e K) K) at hnext
  rw [show (t - 1) + 1 = t by omega] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  rw [hW] at hrep hdigits
  refine ⟨hW,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem route_after_initial_hold (q : Nat → Nat) (m finish : Nat)
    (hm : 1 ≤ m) (hr : Route 1 (interval q 2 (m + 1)) finish)
    (h2 : q 2 = 9) : q 3 = 9 ∨ q 3 = 14 := by
  have hnext : ∀ (a b : Nat) (w : List Nat) (s : Nat),
      Route 1 (a :: b :: w) s → a = 9 → b = 9 ∨ b = 14 := by
    intro a b w s h ha
    cases h with
    | hold _ htail =>
      cases htail with
      | hold _ _ => exact Or.inl rfl
      | move _ => exact Or.inr rfl
    | move _ => change 14 = 9 at ha; omega
  have hlen : m + 1 = (m - 1) + 2 := by omega
  rw [hlen] at hr
  exact hnext (q 2) (q 3) (interval q 4 (m - 1)) finish hr h2

/-- The eight selected rows preceding the original A second predecessor.
All displayed times refer to the same original first-hit source clock t. -/
def EarlierAHistory (t L m : Nat) (f : Nat → Nat) : Prop :=
  ∃ g h i j k l p r : Nat → Nat,
    (Canonical (orbit 196 (t - 3)) g (L - 1) ∧
     Canonical (orbit 196 (t - 4)) h (L - 2) ∧
     Canonical (orbit 196 (t - 5)) i (L - 2) ∧
     Canonical (orbit 196 (t - 6)) j (L - 2) ∧
     Canonical (orbit 196 (t - 7)) k (L - 2) ∧
     Canonical (orbit 196 (t - 8)) l (L - 2) ∧
     Canonical (orbit 196 (t - 9)) p (L - 3) ∧
     Canonical (orbit 196 (t - 10)) r (L - 4)) ∧
    (DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
     DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
     DecimalDigits.carry (columnSum i (L - 2)) (L - 2) = 0 ∧
     DecimalDigits.carry (columnSum j (L - 2)) (L - 2) = 0 ∧
     DecimalDigits.carry (columnSum k (L - 2)) (L - 2) = 0 ∧
     DecimalDigits.carry (columnSum l (L - 2)) (L - 2) = 0 ∧
     DecimalDigits.carry (columnSum p (L - 3)) (L - 3) = 1 ∧
     DecimalDigits.carry (columnSum r (L - 4)) (L - 4) = 1) ∧
    (wordPrefix (columnSum g (L - 1)) (m + 3) =
       [7,7] ++ List.replicate (m + 1) 0 ∧
     wordPrefix (columnSum h (L - 2)) (m + 3) =
       [16] ++ List.replicate (m + 2) 9 ∧
     wordPrefix (columnSum i (L - 2)) 3 = [8,4,9] ∧
     (wordPrefix (columnSum j (L - 2)) 3 = [4,2,4] ∨
       wordPrefix (columnSum j (L - 2)) 3 = [4,2,7]) ∧
     (wordPrefix (columnSum k (L - 2)) 3 = [2,1,2] ∨
       wordPrefix (columnSum k (L - 2)) 3 = [2,1,3]) ∧
     wordPrefix (columnSum l (L - 2)) 3 = [1,0,11] ∧
     wordPrefix (columnSum p (L - 3)) 3 = [10,9,1] ∧
     wordPrefix (columnSum r (L - 4)) 3 = [9,9,11]) ∧
    Route 1 (interval (columnSum i (L - 2)) 2 (m + 1))
      (state (DecimalDigits.carry (columnSum i (L - 2)) (2 + (m + 1)))
        (DecimalDigits.carry (columnSum i (L - 2)) (L - 2 - (2 + (m + 1))))) ∧
    (columnSum l (L - 2) 3 = 3 ∧
     (columnSum p (L - 3) 3 = 2 ∨ columnSum p (L - 3) 3 = 11) ∧
     ((columnSum i (L - 2) 3 = 9 ∧
         DecimalDigits.carry (columnSum l (L - 2)) (L - 6) = 0) ∨
      (columnSum i (L - 2) 3 = 14 ∧
         DecimalDigits.carry (columnSum l (L - 2)) (L - 6) = 1)) ∧
     DecimalDigits.carry (columnSum p (L - 3)) 3 = 0 ∧
     extended (columnSum p (L - 3)) (L - 3) (L - 6) =
       1 + DecimalDigits.carry (columnSum p (L - 3)) (L - 6) ∧
     DecimalDigits.carry (columnSum r (L - 4)) 3 = 1 ∧
     extended (columnSum r (L - 4)) (L - 4) (L - 7) =
       1 + DecimalDigits.carry (columnSum r (L - 4)) (L - 7)) ∧
    ((∀ a, a < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) a = columnSum f (L - 1) a) ∧
     (∀ a, a < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) a = columnSum g (L - 1) a) ∧
     (∀ a, a < L - 2 →
        nextColumns (columnSum i (L - 2)) (L - 2) a = columnSum h (L - 2) a) ∧
     (∀ a, a < L - 2 →
        nextColumns (columnSum j (L - 2)) (L - 2) a = columnSum i (L - 2) a) ∧
     (∀ a, a < L - 2 →
        nextColumns (columnSum k (L - 2)) (L - 2) a = columnSum j (L - 2) a) ∧
     (∀ a, a < L - 2 →
        nextColumns (columnSum l (L - 2)) (L - 2) a = columnSum k (L - 2) a) ∧
     (∀ a, a < L - 2 →
        nextColumns (columnSum p (L - 3)) (L - 3) a = columnSum l (L - 2) a) ∧
     (∀ a, a < L - 3 →
        nextColumns (columnSum r (L - 4)) (L - 4) a = columnSum p (L - 3) a))

/-- A selected late fourteen-zero row carries the complete earlier
history. No new inverse enumeration or independent numerical row is used. -/
theorem actual_zero_earlier_history (t L m : Nat) (f : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m) (hwidth : 2 * m + 13 ≤ L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hp : wordPrefix (columnSum f (L - 1)) (m + 3) =
      [14,14] ++ List.replicate (m + 1) 0) :
    EarlierAHistory t L m f := by
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg⟩ :=
    AZeroRunActual.actual_fourteens_zero_predecessors
      (t - 2) (L - 1) (m + 1) f (by omega) (by omega)
      (by omega) hf hp
  simp only [Nat.sub_sub,Nat.reduceAdd] at hg hh hch hph hhg
  have hh0 : columnSum h (L - 2) 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum h (L - 2)) (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph 0 (by omega)
  have hhnine : ∀ a, a < m + 2 → columnSum h (L - 2) (a + 1) = 9 := by
    intro a ha
    have hv := ZeroGapBWhole.prefix_value (columnSum h (L - 2)) (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph (a + 1) (by omega)
    change columnSum h (L - 2) (a + 1) =
      (List.replicate (m + 2) 9).getD a 0 at hv
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,ha] using hv
  obtain ⟨i,hi,hci,hi0,hi1,hroute,hih⟩ :=
    AZeroEarlierRoute.previous_sixteen_nine_run
      (t - 4) (L - 2) (m + 1) h (by omega) (by omega) (by omega)
      hh hh0 hhnine
  simp only [Nat.sub_sub,Nat.reduceAdd] at hi
  let finish := state
    (DecimalDigits.carry (columnSum i (L - 2)) (2 + (m + 1)))
    (DecimalDigits.carry (columnSum i (L - 2)) (L - 2 - (2 + (m + 1))))
  have hroute' : Route 1 (interval (columnSum i (L - 2)) 2 ((m - 1) + 2))
      finish := by
    simpa only [show (m - 1) + 2 = m + 1 by omega] using hroute
  have hi2 : columnSum i (L - 2) 2 = 9 :=
    AZeroFirstMove.actual_initial_neutral_hold
      (t - 5) (L - 2) (m - 1) finish i (by omega) (by omega)
      hi hi0 hi1 hroute'
  have hi3 : columnSum i (L - 2) 3 = 9 ∨ columnSum i (L - 2) 3 = 14 :=
    route_after_initial_hold (columnSum i (L - 2)) m finish
      (by omega) hroute hi2
  have hpi : wordPrefix (columnSum i (L - 2)) 3 = [8,4,9] := by
    change [columnSum i (L - 2) 0,columnSum i (L - 2) 1,
      columnSum i (L - 2) 2] = [8,4,9]
    rw [hi0,hi1,hi2]
  obtain ⟨j,k,l0,hj,hk,_,hcj,hck,_,hpj,hpk,_,hji,hkj,_⟩ :=
    AZeroTripleHistory.previous_three_triple_rows
      (t - 5) (L - 2) i (by omega) (by omega) hi hi0 hi1 (Or.inl hi2)
  simp only [Nat.sub_sub,Nat.reduceAdd] at hj hk
  obtain ⟨l,p,hl,hpCan,hpl,hcp,hpp,hplow,hpdelay,hplmap,hl3,hp3,hcases⟩ :=
    AZeroHoldFourth.late_initial_hold_fourth
      (t - 5) (L - 2) i (by omega) (by omega) hi hi0 hi1 hi2 hi3
  simp only [Nat.sub_sub,Nat.reduceAdd] at
    hl hpCan hcp hpp hplow hpdelay hplmap hcases
  -- The two existing consumers may choose different digit functions for
  -- the1011 row. Canonical uniqueness binds the selected l to the SAME k.
  obtain ⟨hwl,hlk⟩ :=
    selected_previous_columns (t - 7) (L - 2) (L - 2) l k (by omega)
      (by simpa only [Nat.sub_sub,Nat.reduceAdd] using hl) hk
  have hcl : DecimalDigits.carry (columnSum l (L - 2)) (L - 2) = 0 := by
    by_cases hc : DecimalDigits.carry (columnSum l (L - 2)) (L - 2) = 0
    · exact hc
    · simp only [nextWidth,hc,if_false] at hwl
      omega
  obtain ⟨r,hr,hcr,hpr,hrlow,hrdelay,hrp⟩ :=
    AZeroNineEntrance.late_previous_ten_nine_one
      (t - 9) (L - 3) p (by omega) (by omega) hpCan hpp
  simp only [Nat.sub_sub,Nat.reduceAdd] at
    hr hcr hpr hrlow hrdelay hrp
  exact ⟨g,h,i,j,k,l,p,r,
    ⟨hg,hh,hi,hj,hk,hl,hpCan,hr⟩,
    ⟨hcg,hch,hci,hcj,hck,hcl,hcp,hcr⟩,
    ⟨hpg,hph,hpi,hpj,hpk,hpl,hpp,hpr⟩,
    hroute,
    ⟨hl3,hp3,hcases,hplow,hpdelay,hrlow,hrdelay⟩,
    ⟨hgf,hhg,hih,hji,hkj,hlk,hplmap,hrp⟩⟩

/-- The original uniform frontier, with the SAME selected A rows extended
backward. The B clause below is byte-for-byte the original B alternative. -/
def EarlierFrontier (t L : Nat) (d : Nat → Nat) : Prop :=
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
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
            ((wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 13 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L)) ∧
        (∀ a, a < L →
          nextColumns (columnSum e L) L a = columnSum d L a) ∧
        (∀ a, a < L →
          nextColumns (columnSum f (L - 1)) (L - 1) a = columnSum e L a) ∧
        EarlierAHistory t L m f) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L)

/-- Strengthen only the A branch of the existing frontier. All original
follower, literal-tail, width and carry facts remain attached to e and f. -/
theorem uniform_frontier_earlier_history (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfront : FirstHitUniformFrontier.UniformFrontier t L d) :
    EarlierFrontier t L d := by
  unfold EarlierFrontier
  rcases hfront with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    have hmem :
        wordPrefix (columnSum f (L - 1)) (m + 5) ∈
          ASecondZeroSurvivors.rowsZeroSurvivors m ∨
        wordPrefix (columnSum f (L - 1)) (m + 5) ∈
          ASecondZeroSurvivors.rowsElevenSurvivors m := by
      rcases hrows with hz | he
      · exact Or.inl hz.2.2.1
      · exact Or.inr he.2.2.1
    have hw : 2 * m + 13 ≤ L := by
      rcases hrows with hz | he
      · rcases hz.2.2.2 with h55 | h514 | h145 | h1414
        · exact h55.2
        · exact h514.2
        · exact h145.2
        · exact h1414.2
      · exact he.2.2.2
    have hpf := survivor_zero_prefix (columnSum f (L - 1)) m hmem
    have hhistory := actual_zero_earlier_history t L m f ht hm hw hf hpf
    obtain ⟨_,hecols⟩ :=
      selected_previous_columns t L L e d (by omega) he hcan
    obtain ⟨_,hfcols⟩ :=
      selected_previous_columns (t - 1) (L - 1) L f e (by omega)
        (by simpa only [Nat.sub_sub,Nat.reduceAdd] using hf) he
    exact Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,
      hrows,hwidth,hecols,hfcols,hhistory⟩
  · exact Or.inr hB

theorem actual_first_hit_overflow_earlier_history (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    EarlierFrontier t L d := by
  exact uniform_frontier_earlier_history t L d ht hcan
    (FirstHitUniformFrontier.actual_first_hit_overflow_uniform_frontier
      t L d (by omega) hcan hc hfirst hpal)

/-- Existing finite110 acceptance supplies the clock; no finite row is
recomputed in this consumer. The first-hit and overflow premises are kept. -/
theorem actual_first_hit_overflow_earlier_history_all_times
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    EarlierFrontier t L d := by
  have ht : 110 ≤ t := by
    by_cases h : 110 ≤ t
    · exact h
    · exact False.elim
        (Finite110.no_palindrome_through_110 (t + 1) (by omega) hpal)
  exact actual_first_hit_overflow_earlier_history t L d ht hcan hc hfirst hpal

#print axioms actual_zero_earlier_history
#print axioms uniform_frontier_earlier_history
#print axioms actual_first_hit_overflow_earlier_history
#print axioms actual_first_hit_overflow_earlier_history_all_times
end Direct196Overflow.FirstHitEarlierHistory
