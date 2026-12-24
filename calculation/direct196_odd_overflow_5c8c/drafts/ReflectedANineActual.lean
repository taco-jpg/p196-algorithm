import P196.Direct196Overflow.ReflectedANine

/-!
The incoming overflowing branch of the complete-A first-hit contract.
All source and target rows are canonical representations of the SAME
ordinary196 trajectory. Finite-list adapters only connect existing APIs.
-/
namespace Direct196Overflow.ReflectedANineActual
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
open ReflectedANine
open P196.Agent9.InverseFibers (mirror)

private theorem prefix_canonical (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    P196.Agent2.OverflowFibers.Canonical (wordPrefix q L) := by
  let w := wordPrefix q L
  have hwlen : w.length = L := prefix_length q L
  have hget : ∀ i, i < L → (w[i]?).getD 0 = q i := by
    intro i hi
    simpa only [List.getD_eq_getElem?_getD] using
      (ZeroGapBWhole.prefix_value q L w rfl i hi).symm
  change P196.Agent2.OverflowFibers.Canonical w
  refine ⟨?_,?_,?_,?_⟩
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      have hiL : i < L := by simpa only [hwlen] using hj
      have hri : L - 1 - i < L := by omega
      have he : (w.reverse[i]?).getD 0 = (w[i]?).getD 0 := by
        rw [List.getElem?_reverse hj, hwlen, hget _ hri, hget _ hiL]
        exact (ha.2.2.2.1 i hiL).symm
      simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some] using he
  · intro x hx
    obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hx
    have hiL : i < L := by simpa only [hwlen] using hi
    have he := hget i hiL
    simp only [List.getElem?_eq_getElem hi, Option.getD_some, heq] at he
    rw [he]
    exact ha.2.2.1 i hiL
  · have hhead : w.headD 0 = (w[0]?).getD 0 := by
      cases w <;> rfl
    rw [hhead,hget 0 ha.1]
    exact ha.2.1
  · intro hodd
    have hoddL : L % 2 = 1 := by simpa only [hwlen] using hodd
    have hi : L / 2 < L := by omega
    have hiw : L / 2 < w.length := by omega
    have hentry : w[L / 2]! = q (L / 2) := by
      rw [P196.Agent2.OverflowFibers.getElemBang_eq w (L / 2) hiw]
      simpa only [List.getElem?_eq_getElem hiw, Option.getD_some] using hget (L / 2) hi
    rw [hwlen,hentry]
    exact ha.2.2.2.2 (L / 2) hi (by omega)

/-- Existing numeric normalization plus canonical uniqueness fixes the
complete successor list of one actual ordinary step. -/
private theorem actual_prefix_step (n : Nat) (d e : Nat → Nat) (L M : Nat)
    (hd : Canonical n d L) (he : Canonical (step n) e M) :
    Agent8.stepWord (wordPrefix (columnSum d L) L) =
      wordPrefix (columnSum e M) M := by
  let w := wordPrefix (columnSum d L) L
  change Agent8.stepWord w = wordPrefix (columnSum e M) M
  have hwlen : w.length = L := prefix_length _ _
  have hcan : Canonical n d w.length := by simpa only [hwlen] using hd
  have hrep : ∀ i, i < w.length →
      columnSum d w.length i = (w[i]?).getD 0 := by
    intro i hi
    have hiL : i < L := by omega
    simpa only [hwlen,List.getD_eq_getElem?_getD] using
      ZeroGapBWhole.prefix_value (columnSum d L) L w rfl i hiL
  obtain ⟨f,hf,hr⟩ := Agent1.Periodic.actual_step_representation n d w hcan hrep
  obtain ⟨hW,hfg⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hf he
  rw [hW] at hr hfg
  apply List.ext_getElem
  · simpa only [prefix_length] using hW
  · intro i hi hj
    have hiM : i < M := by simpa only [prefix_length] using hj
    have hcols : columnSum f M i = columnSum e M i := by
      simp only [columnSum,reflected]
      rw [hfg i hiM,hfg (M - 1 - i) (by omega)]
    have htarget := ZeroGapBWhole.prefix_value (columnSum e M) M
      (wordPrefix (columnSum e M) M) rfl i hiM
    have hpoint := (hr i hiM).symm.trans (hcols.trans htarget)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj,Option.getD_some] using hpoint

/-- The two existing width and carry theorems suffice for the list carry.
No carry recurrence or independent high port is introduced here. -/
private theorem list_carry_one_of_growth (w : List Nat)
    (hb : ∀ x ∈ w, x ≤ 18)
    (hg : (Agent8.stepWord w).length = w.length + 1) :
    P196.Agent2.OverflowFibers.carryAt w 0 w.length = 1 := by
  have hbound := P196.Agent2.OverflowFibers.carryAt_bound w 0 w.length (by decide) hb
  have hwidth := P196.Agent2.OverflowFibers.normalize_length w 0
  have hnormal : (Agent8.normalize w 0).length = w.length + 1 := by
    simpa only [Agent8.stepWord,Agent8.pair_length] using hg
  by_cases hz : P196.Agent2.OverflowFibers.carryAt w 0 w.length = 0
  · have hsame : (Agent8.normalize w 0).length = w.length := by
      simpa only [hz,if_pos rfl,Nat.add_zero] using hwidth
    have himpossible : w.length = w.length + 1 := hsame.symm.trans hnormal
    omega
  · omega

/-- The same actual time-(t-4) predecessor is selected before splitting on
its carry. In its overflowing branch it has the exact odd source width and
satisfies the physical product; the complete target remains time t-3. -/
theorem first_hit_full_A_incoming_product (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ u : List Nat, ∃ f : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      2 * u.length = m + 1 ∧ 1 ≤ u.length ∧
      RegularInverse.Accepts TargetEdge TargetFinal .start (7 :: 7 :: u) ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) = mirror (7 :: 7 :: u) ∧
      Canonical (orbit 196 (t - 4)) f K ∧
      nextWidth (columnSum f K) K = m + 5 ∧
      (DecimalDigits.carry (columnSum f K) K = 1 →
        K = m + 4 ∧
        RegularFullOddOverflow.productAccept TargetEdge TargetFinal .start
          (u.length + 1)
          (fun i => ((wordPrefix (columnSum f K) K)[i]?).getD 0)) := by
  obtain ⟨hodd,e,u,he,hce,hu,hup,haccept,hword⟩ :=
    first_hit_full_A_target_half t m d ht hm hcan hp hfirst
  obtain ⟨f,K,hf,hW,_⟩ := ZeroGapASecondActual.previous_columns
    (t - 3) (m + 5) e (by omega) he
  rw [show (t - 3) - 1 = t - 4 by omega] at hf
  refine ⟨hodd,e,u,f,K,he,hce,hu,hup,haccept,hword,hf,hW,?_⟩
  intro hg
  have hK : K = m + 4 := by
    unfold nextWidth at hW
    rw [hg] at hW
    simp only [Nat.one_ne_zero,if_false] at hW
    omega
  let w := wordPrefix (columnSum f K) K
  have hwlen : w.length = K := prefix_length _ _
  have hcanon : P196.Agent2.OverflowFibers.Canonical w :=
    prefix_canonical (columnSum f K) K (canonical_admissible _ _ _ hf)
  have heNext : Canonical (step (orbit 196 (t - 4))) e (m + 5) := by
    change Canonical (orbit 196 ((t - 4) + 1)) e (m + 5)
    rw [show (t - 4) + 1 = t - 3 by omega]
    exact he
  have hstep := actual_prefix_step (orbit 196 (t - 4)) f e K (m + 5) hf heNext
  have hstepFull : Agent8.stepWord w = mirror (7 :: 7 :: u) := hstep.trans hword
  have hstepLen : (Agent8.stepWord w).length = w.length + 1 := by
    have hh := congrArg List.length hstep
    simp only [prefix_length] at hh
    change (Agent8.stepWord w).length = m + 5 at hh
    omega
  have hcarryAt := list_carry_one_of_growth w hcanon.2.1 hstepLen
  have hsource : w.length = 2 * (u.length + 1) + 1 := by omega
  have hprod := (RegularFullOddOverflow.productAccept_iff_actual
    TargetEdge TargetFinal .start w (u.length + 1) hsource hcanon).mpr
    ⟨7 :: 7 :: u,haccept,rfl,hcanon,hcarryAt,hstepFull⟩
  exact ⟨hK,hprod⟩

#print axioms first_hit_full_A_incoming_product
end Direct196Overflow.ReflectedANineActual
