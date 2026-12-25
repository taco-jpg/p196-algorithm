import P196.Direct196Nongrowth.FixedIncomingSevenTerminal

namespace P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Four implications selected from the already saved seventh-column ports. -/
def rules : List (List Nat × List Nat × Nat × List Nat) :=
  [([10,6,9,1,17,9],[1,7,15,10,9,8],3,[12]),
   ([9,16,11,9,7,2],[10,6,9,1,17,9],12,[9]),
   ([18,16,13,5,2,0],[9,16,11,9,7,2],9,[9,18]),
   ([18,16,13,5,11,9],[9,16,11,9,7,2],9,[18])]

theorem checked_rules :
    rules.all (fun row => (List.range 19).all (fun a =>
      decide (row.2.1 ++ [row.2.2.1] ∈
        walk [row.1 ++ [a]] [row.2.1] → a ∈ row.2.2.2))) = true := by
  decide

/-- Apply the accepted walk theorem to these SAME two canonical rows. -/
private theorem numeric_one_edge
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 7 ≤ W) (hL : 7 ≤ L) (p q : List Nat)
    (hp : wordPrefix (columnSum e W) 6 = p)
    (hq : wordPrefix (columnSum d L) 6 = q) :
    q ++ [columnSum d L 6] ∈ walk [p ++ [columnSum e W 6]] [q] := by
  let D : Nat → Nat → Nat := fun i => if i = 0 then e else d
  let widths : Nat → Nat := fun i => if i = 0 then W else L
  have hp7 : wordPrefix (columnSum e W) 7 = p ++ [columnSum e W 6] := by
    change wordPrefix (columnSum e W) 6 ++ [columnSum e W 6] = _
    rw [hp]
  have hq7 : wordPrefix (columnSum d L) 7 = q ++ [columnSum d L 6] := by
    change wordPrefix (columnSum d L) 6 ++ [columnSum d L 6] = _
    rw [hq]
  have hc : ∀ i : Nat, i ≤ [q].length →
      Canonical (orbit n (0+i)) (D i) (widths i) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by
      simp only [List.length_singleton] at hi
      omega
    rcases hi' with rfl | rfl
    · simpa [D,widths,orbit] using he
    · simpa [D,widths,orbit] using hd
  have hw : ∀ i : Nat, i ≤ [q].length → 7 ≤ widths i := by
    intro i hi
    by_cases hz : i = 0
    · simpa only [widths,if_pos hz] using hW
    · simpa only [widths,if_neg hz] using hL
  have hnext : ∀ i : Nat, i < [q].length →
      wordPrefix (columnSum (D (i+1)) (widths (i+1))) 6 = [q][i]! := by
    intro i hi
    have hz : i = 0 := by
      simp only [List.length_singleton] at hi
      omega
    subst i
    simpa [D,widths] using hq
  have hstart : wordPrefix (columnSum (D 0) (widths 0)) 7 ∈
      [p ++ [columnSum e W 6]] := by
    simpa [D,widths] using hp7
  have hwalk := FixedIncomingSevenTerminal.walk_contains_numeric
    [q] [p ++ [columnSum e W 6]] n 0 D widths hc hw hnext hstart
  simpa [D,widths,hq7] using hwalk

/-- The selected port constraints hold for the supplied canonical predecessor. -/
theorem numeric_predecessor_seventh
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L)
    (hW : 7 ≤ W) (hL : 7 ≤ L)
    (p q : List Nat) (v : Nat) (allowed : List Nat)
    (hcase : (p,q,v,allowed) ∈ rules)
    (hp : wordPrefix (columnSum e W) 6 = p)
    (hq : wordPrefix (columnSum d L) 6 = q)
    (hv : columnSum d L 6 = v) : columnSum e W 6 ∈ allowed := by
  have ha := NormalizationBridge.canonical_admissible n e W he
  have hbound := ha.2.2.1 6 (by omega)
  have hrow := (List.all_eq_true.mp checked_rules) (p,q,v,allowed) hcase
  have hchecked := of_decide_eq_true
    ((List.all_eq_true.mp hrow) (columnSum e W 6)
      (List.mem_range.mpr (by omega)))
  have hwalk := numeric_one_edge n e d W L he hd hW hL p q hp hq
  rw [hv] at hwalk
  exact hchecked hwalk

/-- The SAME recent three rows rule out middle widths twelve and thirteen. -/
theorem numeric_three_row_width
    (n : Nat) (j k d : Nat → Nat) (J K L : Nat)
    (hj : Canonical n j J) (hk : Canonical (step n) k K)
    (hd : Canonical (step (step n)) d L)
    (hJ : 12 ≤ J) (hK : 7 ≤ K) (hL : 7 ≤ L)
    (hwidth : L = J+2)
    (hpj : wordPrefix (columnSum j J) 6 = [9,16,11,9,7,2])
    (hpk : wordPrefix (columnSum k K) 6 = [10,6,9,1,17,9])
    (hpd : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) :
    14 ≤ J ∧ 16 ≤ L ∧ columnSum k K 6 = 12 ∧ columnSum j J 6 = 9 := by
  have hk_mem := numeric_predecessor_seventh (step n) k d K L hk hd hK hL
    [10,6,9,1,17,9] [1,7,15,10,9,8] 3 [12] (by decide) hpk hpd hthree
  have hk12 : columnSum k K 6 = 12 := List.mem_singleton.mp hk_mem
  have hj_mem := numeric_predecessor_seventh n j k J K hj hk (by omega) hK
    [9,16,11,9,7,2] [10,6,9,1,17,9] 12 [9] (by decide) hpj hpk hk12
  have hj9 : columnSum j J 6 = 9 := List.mem_singleton.mp hj_mem
  have hj5 : columnSum j J 5 = 2 := by
    have hh := congrArg (fun xs : List Nat => xs[5]!) hpj
    exact hh
  have hJ14 : 14 ≤ J := by
    by_cases hn : 14 ≤ J
    · exact hn
    · have hjwidth : J = 12 ∨ J = 13 := by omega
      rcases hjwidth with rfl | rfl
      · change j 5 + j 6 = 2 at hj5
        change j 6 + j 5 = 9 at hj9
        omega
      · change j 6 + j 6 = 9 at hj9
        omega
  exact ⟨hJ14,by omega,hk12,hj9⟩

#print axioms checked_rules
#print axioms numeric_predecessor_seventh
#print axioms numeric_three_row_width
end P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities
