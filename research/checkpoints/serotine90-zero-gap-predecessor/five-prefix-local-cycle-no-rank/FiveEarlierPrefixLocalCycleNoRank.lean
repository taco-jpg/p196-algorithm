import P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates

/-! SOURCE_ONLY_UNCOMPILED. A positive prefix-local closed path cannot
belong to any CheckedRows finite rank tree. The saved edge theorem is reused;
no inverse enumeration or saved edge certificate is recomputed here.
This is a rank-certificate obstruction, not a full-word or original196 cycle. -/
namespace P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank
open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

private theorem positive_closed_path_absent
    (tree : RankTree) (pred : Word → List Word)
    (R : Word → Word → Prop)
    (checked : CheckedRows tree pred)
    (complete : ∀ p q, R p q → q ∈ pred p)
    (n : Nat) (p : Word)
    (path : BackPath R n p p) (hn : 0<n) :
    lookup tree p=none := by
  cases hLookup : lookup tree p with
  | none => rfl
  | some r =>
    obtain ⟨s,hs,hLe⟩ := backPath_rank checked complete path hLookup
    have hsr : s=r := Option.some.inj (hs.symm.trans hLookup)
    subst s
    omega

private theorem recorded_cycle_path :
    BackPath (fun p q : Word => (p,q) ∈ localCycleEdges)
      17 [5,7,12,9,9] [5,7,12,9,9] := by
  exact BackPath.step (p := [5,7,12,9,9]) (q := [14,2,9,9,9]) (n := 16)
      (List.Mem.head _)
      (BackPath.step (p := [14,2,9,9,9]) (q := [7,1,4,9,9]) (n := 15)
      (List.Mem.tail _ (List.Mem.head _))
      (BackPath.step (p := [7,1,4,9,9]) (q := [3,10,11,14,9]) (n := 14)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      (BackPath.step (p := [3,10,11,14,9]) (q := [12,16,4,9,9]) (n := 13)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
      (BackPath.step (p := [12,16,4,9,9]) (q := [6,8,2,4,9]) (n := 12)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
      (BackPath.step (p := [6,8,2,4,9]) (q := [15,11,9,13,5]) (n := 11)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
      (BackPath.step (p := [15,11,9,13,5]) (q := [7,15,14,6,2]) (n := 10)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
      (BackPath.step (p := [7,15,14,6,2]) (q := [16,17,15,9,11]) (n := 9)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
      (BackPath.step (p := [16,17,15,9,11]) (q := [8,8,17,14,5]) (n := 8)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
      (BackPath.step (p := [8,8,17,14,5]) (q := [4,4,8,17,2]) (n := 7)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
      (BackPath.step (p := [4,4,8,17,2]) (q := [2,2,4,8,11]) (n := 6)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
      (BackPath.step (p := [2,2,4,8,11]) (q := [11,0,13,4,7]) (n := 5)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
      (BackPath.step (p := [11,0,13,4,7]) (q := [5,10,6,2,3]) (n := 4)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
      (BackPath.step (p := [5,10,6,2,3]) (q := [2,15,2,11,1]) (n := 3)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
      (BackPath.step (p := [2,15,2,11,1]) (q := [1,7,11,5,0]) (n := 2)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))
      (BackPath.step (p := [1,7,11,5,0]) (q := [10,15,5,0,0]) (n := 1)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))
      (BackPath.step (p := [10,15,5,0,0]) (q := [5,7,12,9,9]) (n := 0)
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
      (BackPath.refl [5,7,12,9,9])))))))))))))))))

theorem checked_local_cycle_no_rank
    (tree : RankTree) (checked : CheckedRows tree prefixPredecessors) :
    lookup tree [5,7,12,9,9]=none := by
  have complete : ∀ p q : Word,
      (p,q) ∈ localCycleEdges → q ∈ prefixPredecessors p := by
    intro p q hEdge
    exact List.contains_iff.mp
      ((List.all_eq_true.mp checked_local_cycle_edges) (p,q) hEdge)
  exact positive_closed_path_absent tree prefixPredecessors
    (fun p q : Word => (p,q) ∈ localCycleEdges) checked complete
    17 [5,7,12,9,9] recorded_cycle_path (Nat.zero_lt_succ 16)

#print axioms checked_local_cycle_no_rank
end P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank
