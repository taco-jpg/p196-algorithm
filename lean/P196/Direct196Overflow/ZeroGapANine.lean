import P196.Direct196Overflow.ZeroGapAFirstHit
import P196.Direct196Overflow.ZeroGapBFull

/-! Complete predecessor contract for the surviving A nine-filled word.
The six nine-run transitions are the existing ZeroGapBSecond.edges. Only
the actual terminal target[14,14] differs from the B suffix contract. -/
namespace Direct196Overflow.ZeroGapANine
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge Agent124.PrefixK Agent124.FastPred SevenColumn
open ZeroGapBSecond RegularInverse
open ZeroGapBFull (Edge)
set_option Elab.async false

def tail : State → List Nat
  | .s00 => [7,7]
  | .s01 => [17,6]
  | .s11 => [16,16]
  | .s10 => [6,17]

private theorem tail_checked (s : State) :
    noPred2 [14,14] (low s) (high s) = [tail s] := by
  cases s <;> decide +kernel

private theorem nine_step (s : State) (w : List Nat) :
    noPred2 (9 :: w) (low s) (high s) =
      (edges s).flatMap (fun e =>
        (noPred2 w (low e.2) (high e.2)).map (fun v => e.1 :: v)) := by
  cases s <;> simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq,
    low, high, edges]

private theorem run_of_member (n : Nat) (s : State) (p : List Nat)
    (hp : p ∈ noPred2 (List.replicate n 9 ++ [14,14]) (low s) (high s)) :
    ∃ v z, v.length = n ∧ Run Edge s v z ∧ p = v ++ tail z := by
  induction n generalizing s p with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, tail_checked] at hp
      have he := List.mem_singleton.mp hp
      subst p
      exact ⟨[],s,rfl,rfl,rfl⟩
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append, nine_step] at hp
      obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
      rcases e with ⟨a,r⟩
      obtain ⟨p',hp',heq⟩ := List.mem_map.mp hp
      subst p
      obtain ⟨v,z,hlen,hrun,hword⟩ := ih r p' hp'
      refine ⟨a :: v,z,by simp [hlen],?_,?_⟩
      · exact ⟨r,he,hrun⟩
      · simp only [hword, List.cons_append]

private theorem no_front (w : List Nat) :
    noPred2 (14 :: 14 :: w) 0 0 =
      (noPred2 w 0 0).map (fun v => 7 :: 7 :: v) := by
  simp [noPred2, noOK, noCandidate, Nat.blt, Nat.ble, Nat.beq,
    List.map_map, Function.comp_def]

private theorem overflow_front (w : List Nat) :
    ovPred2 (14 :: 14 :: w) = [] := by
  simp [ovPred2, ovTailPred2, ovOK, overflowFirst, overflowCandidate,
    Nat.blt, Nat.ble, Nat.beq]

private theorem filter_front (rows : List (List Nat)) :
    (rows.map (fun v => 7 :: 7 :: v)).filter headPos =
      rows.map (fun v => 7 :: 7 :: v) := by
  induction rows with
  | nil => rfl
  | cons w rows ih => simp [headPos, Nat.blt, Nat.ble, Nat.beq, ih]

/-- The exact existing predecessor relation forces a nine-run path using
the shared four-state grammar and the actual terminal target[14,14]. -/
theorem predecessor_contract (m : Nat) (p : List Nat)
    (hp : LongCompatible (ZeroGapAFull.nineFourteen m) p) :
    ∃ v z, v.length = m + 1 ∧ Run Edge State.s00 v z ∧
      p = 7 :: 7 :: (v ++ tail z) := by
  have hm := longCompatible_mem_pred2 hp
  have he : pred2 (ZeroGapAFull.nineFourteen m) =
      (noPred2 (List.replicate (m + 1) 9 ++ [14,14]) 0 0).map
        (fun v => 7 :: 7 :: v) := by
    unfold ZeroGapAFull.nineFourteen
    simpa only [pred2, no_front, overflow_front, List.append_nil] using
      filter_front (noPred2 (List.replicate (m + 1) 9 ++ [14,14]) 0 0)
  rw [he] at hm
  obtain ⟨w,hw,hword⟩ := List.mem_map.mp hm
  obtain ⟨v,z,hlen,hrun,hsuffix⟩ := run_of_member (m + 1) State.s00 w hw
  exact ⟨v,z,hlen,hrun,by simpa only [hsuffix] using hword.symm⟩

private theorem terminal_zero (q : Nat → Nat) (n : Nat)
    (v : List Nat) (z : State)
    (ha : Admissible (n + 4) q) (hlen : v.length = n)
    (hp : wordPrefix q (n + 4) = 7 :: 7 :: (v ++ tail z)) :
    z = State.s00 := by
  have h0 : q 0 = 7 := by
    simpa using ZeroGapBWhole.prefix_value q (n + 4) _ hp 0 (by omega)
  have hlast : q (n + 3) = (tail z).getD 1 0 := by
    have hv := ZeroGapBWhole.prefix_value q (n + 4) _ hp (n + 3) (by omega)
    have he : (7 :: 7 :: (v ++ tail z)).getD (n + 3) 0 =
        (tail z).getD 1 0 := by
      change (v ++ tail z).getD (n + 1) 0 = (tail z).getD 1 0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen]
      rw [show n + 1 - n = 1 by omega] <;> rfl
    exact hv.trans he
  have hs := ha.2.2.2.1 0 (by omega)
  rw [h0, show n + 4 - 1 - 0 = n + 3 by omega, hlast] at hs
  cases z with
  | s00 => rfl
  | s01 =>
      change 7 = 6 at hs
      omega
  | s11 =>
      change 7 = 16 at hs
      omega
  | s10 =>
      change 7 = 17 at hs
      omega

private theorem middle_value (q : Nat → Nat) (n : Nat) (v : List Nat)
    (hlen : v.length = n)
    (hp : wordPrefix q (n + 4) = 7 :: 7 :: (v ++ [7,7]))
    (i : Nat) (hi : i < n) :
    q (i + 2) = v.getD i 0 := by
  have hv := ZeroGapBWhole.prefix_value q (n + 4) _ hp (i + 2) (by omega)
  have he : (7 :: 7 :: (v ++ [7,7])).getD (i + 2) 0 = v.getD i 0 := by
    change (v ++ [7,7]).getD i 0 = v.getD i 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)] <;> rfl
  exact hv.trans he

/-- A complete nineFourteen word at positive actual196 time has a
same-width, zero-carry predecessor. Its complete middle must be a symmetric
state00-to-state00 run in the existing nine grammar. -/
theorem actual_nine_predecessor (t m : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d (m + 5))
    (hp : wordPrefix (columnSum d (m + 5)) (m + 5) =
      ZeroGapAFull.nineFourteen m) :
    ∃ e : Nat → Nat, ∃ v : List Nat,
      Canonical (orbit 196 (t - 1)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      v.length = m + 1 ∧ Run Edge State.s00 v State.s00 ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) =
        7 :: 7 :: (v ++ [7,7]) ∧
      ∀ i, i < m + 1 → v.getD i 0 = v.getD (m + 1 - 1 - i) 0 := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t (m + 5) d ht hcan
  let q := columnSum e K
  change nextWidth q K = m + 5 at hW
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hh : nextColumns q K 0 = 14 := by
    have hv : columnSum d (m + 5) 0 = 14 := by
      simpa [ZeroGapAFull.nineFourteen] using
        ZeroGapBWhole.prefix_value (columnSum d (m + 5)) (m + 5)
          (ZeroGapAFull.nineFourteen m) hp 0 (by omega)
    exact (hcols 0 hcan.1).trans hv
  have hc : DecimalDigits.carry q K = 0 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K = 1 := by omega
      have hout := folded_emission_overflow q K 0 ha.1 hone
      have hc0 : DecimalDigits.carry q 0 = 0 := rfl
      simp only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false,
        hone, hc0, Nat.add_zero] at hout
      have hmod : q 0 % 10 < 10 := Nat.mod_lt _ (by decide)
      omega
  have hK : K = m + 5 := by simpa [nextWidth,hc] using hW
  subst K
  have hactual := actual_longCompatible q (m + 5) (m + 5) ha
    (by omega) (Nat.le_refl _)
  have hproject := projectK_congr (m + 5) (nextColumns q (m + 5))
    (columnSum d (m + 5)) (m + 5) hcols
  have hprefix : wordPrefix (nextColumns q (m + 5)) (m + 5) =
      wordPrefix (columnSum d (m + 5)) (m + 5) := by
    simpa only [projectK_long (m + 5) (nextColumns q (m + 5))
      (m + 5) (Nat.le_refl _), projectK_long (m + 5)
      (columnSum d (m + 5)) (m + 5) (Nat.le_refl _)] using hproject
  rw [hprefix,hp] at hactual
  obtain ⟨v,z,hlen,hrun,hword⟩ :=
    predecessor_contract m (wordPrefix q (m + 5)) hactual
  have hz := terminal_zero q (m + 1) v z ha hlen hword
  subst z
  change wordPrefix q (m + 5) = 7 :: 7 :: (v ++ [7,7]) at hword
  refine ⟨e,v,he,hc,hlen,hrun,hword,?_⟩
  intro i hi
  have hj : m + 1 - 1 - i < m + 1 := by omega
  have hl := middle_value q (m + 1) v hlen hword i hi
  have hr := middle_value q (m + 1) v hlen hword (m + 1 - 1 - i) hj
  have hs := ha.2.2.2.1 (i + 2) (by omega)
  rw [hl, show m + 5 - 1 - (i + 2) = (m + 1 - 1 - i) + 2 by omega,
    hr] at hs
  exact hs

/-- The remaining complete-A first-hit branch has an actual third
predecessor with the full symmetric state00 return contract. -/
theorem first_hit_full_A_nine_predecessor (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ v : List Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      v.length = m + 1 ∧ Run Edge State.s00 v State.s00 ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) =
        7 :: 7 :: (v ++ [7,7]) ∧
      ∀ i, i < m + 1 → v.getD i 0 = v.getD (m + 1 - 1 - i) 0 := by
  obtain ⟨hodd,f,hf,_,hnine,_⟩ :=
    ZeroGapAFirstHit.first_hit_full_A_nine t m d ht hm hcan hp hfirst
  obtain ⟨e,v,he,hc,hlen,hrun,hword,hsym⟩ :=
    actual_nine_predecessor (t - 2) m f (by omega) hf hnine
  rw [show (t - 2) - 1 = t - 3 by omega] at he
  exact ⟨hodd,e,v,he,hc,hlen,hrun,hword,hsym⟩

#print axioms predecessor_contract
#print axioms actual_nine_predecessor
#print axioms first_hit_full_A_nine_predecessor

end Direct196Overflow.ZeroGapANine
