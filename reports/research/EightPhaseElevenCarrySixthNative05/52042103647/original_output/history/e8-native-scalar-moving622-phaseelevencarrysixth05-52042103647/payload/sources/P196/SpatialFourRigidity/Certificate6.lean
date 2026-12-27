prelude
import P196.SpatialFourRigidity.Defs
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem checked_edges_6_z0 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨0,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z1 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨1,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z2 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨2,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z3 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨3,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z4 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨4,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z5 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨5,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z6 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨6,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z7 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨7,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z8 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨8,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z9 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨9,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z10 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨10,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z11 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨11,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z12 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨12,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z13 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨13,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z14 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨14,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z15 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨15,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z16 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨16,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z17 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨17,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

private theorem checked_edges_6_z18 :
    ∀ x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨18,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  decide +kernel

/-- The original public statement, assembled from all19 literal-z checks. -/
theorem checked_edges_6 :
    ∀ z x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (6 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (6 : Phase) s d.val,nextX (6 : Phase) s,b.val⟩
    Valid (next (6 : Phase)) u → RankEdge (6 : Phase) s u := by
  intro z
  cases z with
  | mk n0 hn =>
    cases n0 with
    | zero => exact checked_edges_6_z0
    | succ n1 =>
      cases n1 with
      | zero => exact checked_edges_6_z1
      | succ n2 =>
        cases n2 with
        | zero => exact checked_edges_6_z2
        | succ n3 =>
          cases n3 with
          | zero => exact checked_edges_6_z3
          | succ n4 =>
            cases n4 with
            | zero => exact checked_edges_6_z4
            | succ n5 =>
              cases n5 with
              | zero => exact checked_edges_6_z5
              | succ n6 =>
                cases n6 with
                | zero => exact checked_edges_6_z6
                | succ n7 =>
                  cases n7 with
                  | zero => exact checked_edges_6_z7
                  | succ n8 =>
                    cases n8 with
                    | zero => exact checked_edges_6_z8
                    | succ n9 =>
                      cases n9 with
                      | zero => exact checked_edges_6_z9
                      | succ n10 =>
                        cases n10 with
                        | zero => exact checked_edges_6_z10
                        | succ n11 =>
                          cases n11 with
                          | zero => exact checked_edges_6_z11
                          | succ n12 =>
                            cases n12 with
                            | zero => exact checked_edges_6_z12
                            | succ n13 =>
                              cases n13 with
                              | zero => exact checked_edges_6_z13
                              | succ n14 =>
                                cases n14 with
                                | zero => exact checked_edges_6_z14
                                | succ n15 =>
                                  cases n15 with
                                  | zero => exact checked_edges_6_z15
                                  | succ n16 =>
                                    cases n16 with
                                    | zero => exact checked_edges_6_z16
                                    | succ n17 =>
                                      cases n17 with
                                      | zero => exact checked_edges_6_z17
                                      | succ n18 =>
                                        cases n18 with
                                        | zero => exact checked_edges_6_z18
                                        | succ n19 =>
                                          have hzero : n19<0 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (hn)))))))))))))))))))
                                          exact False.elim (Nat.not_lt_zero n19 hzero)

#print axioms checked_edges_6
end SpatialFourRigidity

