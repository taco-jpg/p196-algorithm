import P196.Direct196Overflow.AZeroEarlierMiddle
import P196.Direct196Overflow.AZeroEarlierSeven
import P196.Direct196Overflow.AZeroRunActual
import P196.Direct196Overflow.ASecondZeroSurvivors

/-!
An arbitrary-width follower-zero refinement on the SAME H -> G -> F
history. The preceding common zero fixes both nongrowth boundary ports.
The existing H output2 upper bound and output7 lower bound then eliminate
the three tails containing5. No centre, binary-target, or earlier-palindrome
premise is used, and no claim is made about the remaining inner word.
-/
namespace Direct196Overflow.AZeroFollowerZero
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

private theorem tail_scalar (u v a b x y : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (houter : (u + a) / 10 = 0)
    (hnext : (v + b) / 10 = a)
    (hx : x = u % 10 + (u + a) % 10)
    (hy : y = (v + u / 10) % 10 + (v + b) % 10)
    (hX : x = 5 ∨ x = 14) (hY : y = 5 ∨ y = 14) :
    (x = 5 ∧ u = 2 ∧ 12 ≤ v) ∨
      (x = 14 ∧ u = 7 ∧ (y = 5 → v = 2) ∧
        (y = 14 → v = 7 ∧ b = 0)) := by
  have hu10 : u < 10 := by omega
  have hua10 : u + a < 10 := by omega
  have huquot : u / 10 = 0 := Nat.div_eq_of_lt hu10
  rw [Nat.mod_eq_of_lt hu10,Nat.mod_eq_of_lt hua10] at hx
  rw [huquot,Nat.add_zero] at hy
  rcases hX with hfive | hfourteen
  · have hu2 : u = 2 := by omega
    have ha1 : a = 1 := by omega
    rw [ha1] at hnext
    have hvlarge : 10 ≤ v := by
      by_cases hn : 10 ≤ v
      · exact hn
      · have hv9 : v = 9 := by omega
        have hb1 : b = 1 := by omega
        rw [hv9,hb1] at hy
        rcases hY with hY | hY <;> omega
    have hvquot : v / 10 = 1 := by omega
    have hmod1 := Nat.mod_add_div v 10
    have hmod2 := Nat.mod_add_div (v + b) 10
    rw [hvquot] at hmod1
    rw [hnext] at hmod2
    have hv12 : 12 ≤ v := by
      rcases hY with hY | hY <;> omega
    exact Or.inl ⟨hfive,hu2,hv12⟩
  · have hu7 : u = 7 := by omega
    have ha0 : a = 0 := by omega
    rw [ha0] at hnext
    have hv10 : v < 10 := by omega
    have hvb10 : v + b < 10 := by omega
    rw [Nat.mod_eq_of_lt hv10,Nat.mod_eq_of_lt hvb10] at hy
    exact Or.inr ⟨hfourteen,hu7,(by intro hy5; omega),
      (by intro hy14; constructor <;> omega)⟩

private theorem nongrowth_tail_cases (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hc : DecimalDigits.carry q L = 0)
    (hi : 1 ≤ i) (hfit : i + 1 < L)
    (hnext : ∀ j, j < L → nextColumns q L j = r j)
    (hqzero : q (i - 1) = 0) (hrzero : r (i - 1) = 0)
    (hA : r i = 5 ∨ r i = 14)
    (hB : r (i + 1) = 5 ∨ r (i + 1) = 14) :
    DecimalDigits.carry q i = 0 ∧ DecimalDigits.carry q (L - i) = 0 ∧
      ((r i = 5 ∧ q i = 2 ∧ 12 ≤ q (i + 1)) ∨
       (r i = 14 ∧ q i = 7 ∧
         (r (i + 1) = 5 → q (i + 1) = 2) ∧
         (r (i + 1) = 14 → q (i + 1) = 7 ∧
           DecimalDigits.carry q (L - 1 - (i + 1)) = 0))) := by
  have hlow : DecimalDigits.carry q i = 0 := by
    have hb := carry_bounded q L hq.2.2.1 (i - 1) (by omega)
    have hh : DecimalDigits.carry q ((i - 1) + 1) = 0 := by
      change (q (i - 1) + DecimalDigits.carry q (i - 1)) / 10 = 0
      rw [hqzero]
      omega
    simpa only [show i - 1 + 1 = i by omega] using hh
  have hhigh : DecimalDigits.carry q (L - i) = 0 := by
    have he := folded_emission_no_overflow q L (i - 1)
      (by omega) hq.2.2.2.1 hc
    rw [hnext (i - 1) (by omega),hrzero,hqzero,
      show L - 1 - (i - 1) = L - i by omega] at he
    have hl := carry_bounded q L hq.2.2.1 (i - 1) (by omega)
    have hh := carry_bounded q L hq.2.2.1 (L - i) (by omega)
    omega
  have ht := folded_carry_transition q L i (by omega) hq.2.2.2.1
  have ht' := folded_carry_transition q L (i + 1) hfit hq.2.2.2.1
  have helow : DecimalDigits.carry q (i + 1) = q i / 10 := by
    simpa only [hlow,Nat.add_zero] using ht.1
  have heouter :
      (q i + DecimalDigits.carry q (L - 1 - i)) / 10 = 0 := by
    rw [hhigh] at ht
    exact ht.2.symm
  have henext :
      (q (i + 1) + DecimalDigits.carry q (L - 1 - (i + 1))) / 10 =
        DecimalDigits.carry q (L - 1 - i) := by
    simpa only [show L - (i + 1) = L - 1 - i by omega] using ht'.2.symm
  have heA := folded_emission_no_overflow q L i (by omega) hq.2.2.2.1 hc
  rw [hnext i (by omega),hlow,Nat.add_zero] at heA
  have heB := folded_emission_no_overflow q L (i + 1) hfit hq.2.2.2.1 hc
  rw [hnext (i + 1) hfit,helow] at heB
  refine ⟨hlow,hhigh,?_⟩
  exact tail_scalar (q i) (q (i + 1))
    (DecimalDigits.carry q (L - 1 - i))
    (DecimalDigits.carry q (L - 1 - (i + 1))) (r i) (r (i + 1))
    (hq.2.2.1 i (by omega)) (hq.2.2.1 (i + 1) hfit)
    (carry_bounded q L hq.2.2.1 _ (by omega))
    (carry_bounded q L hq.2.2.1 _ (by omega))
    heouter henext heA heB hA hB

/-- Both complete transition maps use the SAME H and G. The conclusion
is independent of the position of the centre and of all later F cells. -/
theorem same_zero_tail_fourteens (h g f : Nat → Nat) (K L i : Nat)
    (hah : Admissible K h) (hag : Admissible L g)
    (hwidth : K + 1 = L) (hi : 1 ≤ i) (hfit : i + 1 < K)
    (hch : DecimalDigits.carry h K = 1)
    (hcg : DecimalDigits.carry g L = 0)
    (hhg : ∀ j, j < L → nextColumns h K j = g j)
    (hgf : ∀ j, j < L → nextColumns g L j = f j)
    (hhprev : h (i - 1) = 9)
    (hhlo : DecimalDigits.carry h i = 1)
    (hgzero : g (i - 1) = 0) (hfzero : f (i - 1) = 0)
    (hA : f i = 5 ∨ f i = 14)
    (hB : f (i + 1) = 5 ∨ f (i + 1) = 14) :
    f i = 14 ∧ f (i + 1) = 14 ∧
      g i = 7 ∧ g (i + 1) = 7 ∧
      DecimalDigits.carry g i = 0 ∧
      DecimalDigits.carry g (i + 1) = 0 ∧
      DecimalDigits.carry g (i + 2) = 0 ∧
      DecimalDigits.carry g (L - i) = 0 ∧
      DecimalDigits.carry g (L - 1 - i) = 0 ∧
      DecimalDigits.carry g (L - 1 - (i + 1)) = 0 := by
  obtain ⟨hlow,hhigh,hcases⟩ :=
    nongrowth_tail_cases g f L i hag hcg hi (by omega)
      hgf hgzero hfzero hA hB
  rcases hcases with hbad | hgood
  · have hout : nextColumns h K i = 2 :=
      (hhg i (by omega)).trans hbad.2.1
    have hbound := (AZeroEarlierMiddle.overflow_two_next_bound
      h K i hah hi hfit hch hhprev hhlo hout).2
    rw [hhg (i + 1) (by omega)] at hbound
    omega
  · rcases hB with hfive | hfourteen
    · have hout : nextColumns h K i = 7 :=
        (hhg i (by omega)).trans hgood.2.1
      have hbound := (AZeroEarlierSeven.overflow_seven_next_lower
        h K i hah hi hfit hch hhprev hhlo hout).2
      rw [hhg (i + 1) (by omega)] at hbound
      have htwo := hgood.2.2.1 hfive
      omega
    · obtain ⟨hgnext,hinner⟩ := hgood.2.2.2 hfourteen
      have hgi : g i = 7 := hgood.2.1
      have ht := folded_carry_transition g L i (by omega) hag.2.2.2.1
      have ht' := folded_carry_transition g L (i + 1) (by omega) hag.2.2.2.1
      have hlownext : DecimalDigits.carry g (i + 1) = 0 := by
        simpa only [hgi,hlow,Nat.add_zero,Nat.reduceDiv] using ht.1
      have hlownext' : DecimalDigits.carry g (i + 2) = 0 := by
        have hx := ht'.1
        rw [hgnext,hlownext] at hx
        simpa only [show i + 1 + 1 = i + 2 by omega,
          Nat.add_zero,Nat.reduceDiv] using hx
      have hmiddle : DecimalDigits.carry g (L - 1 - i) = 0 := by
        have hx := ht'.2
        rw [hgnext,hinner] at hx
        simpa only [show L - (i + 1) = L - 1 - i by omega,
          Nat.add_zero,Nat.reduceDiv] using hx
      exact ⟨hgood.1,hfourteen,hgi,hgnext,hlow,hlownext,hlownext',
        hhigh,hmiddle,hinner⟩

private theorem zero_prefix_value (q : Nat → Nat) (m a j : Nat)
    (hp : wordPrefix q (m + 3) = [a,a] ++ List.replicate (m + 1) 0)
    (hj : j < m + 1) : q (j + 2) = 0 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 3)
    ([a,a] ++ List.replicate (m + 1) 0) hp (j + 2) (by omega)
  change q (j + 2) = (List.replicate (m + 1) 0).getD j 0 at hv
  simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv

private theorem tail_zero_prefix (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    wordPrefix q (m + 3) = [14,14] ++ List.replicate (m + 1) 0 := by
  have ht := congrArg (fun w : List Nat => w.take (m + 3)) hp
  have he : (wordPrefix q (m + 5)).take (m + 3) = wordPrefix q (m + 3) := by
    simp only [wordPrefix_eq_range_map,← List.map_take,List.take_range,
      Nat.min_eq_left (show m + 3 ≤ m + 5 by omega)]
  rw [he] at ht
  simpa [ZeroGapASecond.join,List.take_append,List.replicate_succ] using ht

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

/-- The selected actual predecessors keep both canonical clocks, widths,
prefixes, terminal carries, and complete maps. The F row is the given d. -/
theorem actual_tail_fourteens_history (t L m a b : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (ha : a = 5 ∨ a = 14) (hb : b = 5 ∨ b = 14) :
    ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) (m + 3) =
        [7,7] ++ List.replicate (m + 1) 0 ∧
      Canonical (orbit 196 (t - 2)) h (L - 1) ∧
      DecimalDigits.carry (columnSum h (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum h (L - 1)) (m + 3) =
        [16] ++ List.replicate (m + 2) 9 ∧
      (∀ j, j < L →
        nextColumns (columnSum g L) L j = columnSum d L j) ∧
      (∀ j, j < L →
        nextColumns (columnSum h (L - 1)) (L - 1) j = columnSum g L j) ∧
      a = 14 ∧ b = 14 ∧
      columnSum g L (m + 3) = 7 ∧ columnSum g L (m + 4) = 7 ∧
      DecimalDigits.carry (columnSum g L) (m + 3) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 4) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 5) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 4)) = 0 ∧
      columnSum h (L - 1) (m + 2) = 9 ∧
      DecimalDigits.carry (columnSum h (L - 1)) (m + 3) = 1 := by
  let qF := columnSum d L
  have hpF : wordPrefix qF (m + 3) =
      [14,14] ++ List.replicate (m + 1) 0 := tail_zero_prefix qF m a b hp
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg⟩ :=
    AZeroRunActual.actual_fourteens_zero_predecessors
      t L (m + 1) d ht (by omega) (by omega) hcan hpF
  let qG := columnSum g L
  let qH := columnSum h (L - 1)
  have hag : Admissible L qG := canonical_admissible _ _ _ hg
  have hah : Admissible (L - 1) qH := canonical_admissible _ _ _ hh
  change DecimalDigits.carry qG L = 0 at hcg
  change DecimalDigits.carry qH (L - 1) = 1 at hch
  change wordPrefix qG (m + 3) = [7,7] ++ List.replicate (m + 1) 0 at hpg
  change wordPrefix qH (m + 3) = [16] ++ List.replicate (m + 2) 9 at hph
  change ∀ j, j < L → nextColumns qG L j = qF j at hgf
  change ∀ j, j < L → nextColumns qH (L - 1) j = qG j at hhg
  have hh0 : qH 0 = 16 := by
    simpa using ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph 0 (by omega)
  have hnines : ∀ j, j < m + 2 → qH (j + 1) = 9 := by
    intro j hj
    have hv := ZeroGapBWhole.prefix_value qH (m + 3)
      ([16] ++ List.replicate (m + 2) 9) hph (j + 1) (by omega)
    change qH (j + 1) = (List.replicate (m + 2) 9).getD j 0 at hv
    simpa [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj] using hv
  have hcarryrun : ∀ j, j ≤ m + 2 → DecimalDigits.carry qH (j + 1) = 1 := by
    intro j
    induction j with
    | zero =>
        intro _
        simp only [Nat.zero_add,DecimalDigits.carry,hh0,Nat.add_zero,Nat.reduceDiv]
    | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hv := hnines j (by omega)
        have hn : DecimalDigits.carry qH ((j + 1) + 1) = 1 := by
          change (qH (j + 1) + DecimalDigits.carry qH (j + 1)) / 10 = 1
          rw [hv,hprev]
        simpa only [Nat.succ_eq_add_one] using hn
  have hhprev : qH ((m + 3) - 1) = 9 := by
    simpa only [show m + 3 - 1 = m + 1 + 1 by omega]
      using hnines (m + 1) (by omega)
  have hhlo : DecimalDigits.carry qH (m + 3) = 1 := by
    simpa only [show m + 2 + 1 = m + 3 by omega]
      using hcarryrun (m + 2) (Nat.le_refl _)
  have hgzero : qG ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega]
      using zero_prefix_value qG m 7 m hpg (by omega)
  have hfzero : qF ((m + 3) - 1) = 0 := by
    simpa only [show m + 3 - 1 = m + 2 by omega]
      using zero_prefix_value qF m 14 m hpF (by omega)
  obtain ⟨hfa,hfb⟩ := tail_values qF m a b hp
  have hA : qF (m + 3) = 5 ∨ qF (m + 3) = 14 := by
    rw [hfa]
    exact ha
  have hB : qF ((m + 3) + 1) = 5 ∨ qF ((m + 3) + 1) = 14 := by
    rw [show m + 3 + 1 = m + 4 by omega,hfb]
    exact hb
  obtain ⟨hf14,hfnext14,hg7,hgnext7,hglow,hglownext,hglownext',
      hghigh,hghighnext,hghighnext'⟩ :=
    same_zero_tail_fourteens qH qG qF (L - 1) L (m + 3)
      hah hag (by omega) (by omega) (by omega) hch hcg hhg hgf
      hhprev hhlo hgzero hfzero hA hB
  have ha14 : a = 14 := hfa.symm.trans hf14
  have hb14 : b = 14 := by
    rw [show m + 3 + 1 = m + 4 by omega,hfb] at hfnext14
    exact hfnext14
  have hg7' : qG (m + 4) = 7 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hgnext7
  have hglow' : DecimalDigits.carry qG (m + 4) = 0 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hglownext
  have hglow'' : DecimalDigits.carry qG (m + 5) = 0 := by
    simpa only [show m + 3 + 2 = m + 5 by omega] using hglownext'
  have hghigh' : DecimalDigits.carry qG (L - 1 - (m + 4)) = 0 := by
    simpa only [show m + 3 + 1 = m + 4 by omega] using hghighnext'
  have hhprev' : qH (m + 2) = 9 := by
    simpa only [show m + 3 - 1 = m + 2 by omega] using hhprev
  exact ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,ha14,hb14,hg7,hg7',
    hglow,hglow',hglow'',hghigh,hghighnext,hghigh',hhprev',hhlo⟩

/-- Of the four old follower-zero rows, only the original fourteen-fourteen
row remains. The follower-eleven row and the arbitrary inner word are not
altered by this theorem. -/
theorem actual_zero_survivor_unique (t L m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hfit : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hrows : wordPrefix (columnSum d L) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m) :
    wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14] := by
  rw [(ASecondZeroSurvivors.zero_survivors_explicit m).1] at hrows
  obtain ⟨tail,htail,hword⟩ := List.mem_map.mp hrows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at htail
  rcases htail with rfl | rfl | rfl | rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hdata⟩ :=
      actual_tail_fourteens_history t L m 5 5 d ht hfit hcan hword.symm
        (Or.inl rfl) (Or.inl rfl)
    have ha := hdata.1
    omega
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hdata⟩ :=
      actual_tail_fourteens_history t L m 5 14 d ht hfit hcan hword.symm
        (Or.inl rfl) (Or.inr rfl)
    have ha := hdata.1
    omega
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hdata⟩ :=
      actual_tail_fourteens_history t L m 14 5 d ht hfit hcan hword.symm
        (Or.inr rfl) (Or.inl rfl)
    have hb := hdata.2.1
    omega
  · exact hword.symm

#print axioms same_zero_tail_fourteens
#print axioms actual_tail_fourteens_history
#print axioms actual_zero_survivor_unique
end Direct196Overflow.AZeroFollowerZero
