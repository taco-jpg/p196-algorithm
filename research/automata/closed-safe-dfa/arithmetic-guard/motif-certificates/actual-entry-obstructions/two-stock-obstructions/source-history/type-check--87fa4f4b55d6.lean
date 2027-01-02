import P196.OriginalMotifTwoStockObstruction
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifTwoStockObstruction
open PaperThreeRun
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false
#check (two_long_runs_boundary :
  ∀ (rs : List Run) (i j H : Nat), Reduced rs → 0 < H →
    i < j → j < rs.length →
    H ≤ (rs.getD i (0,0)).2 → H ≤ (rs.getD j (0,0)).2 →
    ∃ xs ys : List Nat, ∃ a b u : Nat,
      expand rs = xs ++ (List.replicate u a ++ (b::ys)) ∧
      H ≤ u ∧ H ≤ (b::ys).length ∧ a ≠ b)
#check (actual_two_stock_cofinal_blocks :
  ∀ (q : Nat → Nat) (L threshold : Nat) (c : Candidate),
    ActualProfile q L threshold c →
    ∀ (i j : Fin c.1.1.length), i.val < j.val →
      c.2 i = none → c.2 j = none →
      ∀ T m A B : Nat, 0 < m →
        ∃ t x y a : Nat, T ≤ t ∧ A ≤ x ∧
          x+m+B ≤ (iterPairs q L t).1/2 ∧
          A ≤ y ∧ y+B < (iterPairs q L t).1/2 ∧
          (∀ z, x ≤ z → z < x+m → (iterPairs q L t).2 z = a) ∧
          (iterPairs q L t).2 y ≠ a)
#check (no_late_motif_of_two_actual_stocks :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (c : Candidate), ActualProfile q L threshold c →
    ∀ (i j : Fin c.1.1.length), i.val < j.val →
      c.2 i = none → c.2 j = none →
      ∀ (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat),
        (C.frame v).motif ≠ [] →
        foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 ≠
          (C.frame v).word k)
#print axioms P196.OriginalMotifTwoStockObstruction.two_long_runs_boundary
#print axioms P196.OriginalMotifTwoStockObstruction.actual_two_stock_cofinal_blocks
#print axioms P196.OriginalMotifTwoStockObstruction.no_late_motif_of_two_actual_stocks
