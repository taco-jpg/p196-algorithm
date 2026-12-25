import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate

namespace N228RootPrefix1817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Extend the inspected prefix by the next actual bounded coefficient.
The added coefficient is taken from the same source word. -/
def extendOne (S : List (List Nat)) : List (List Nat) :=
  S.flatMap (fun P => (List.range 19).map (fun a => P ++ [a]))

theorem refresh (S : List (List Nat)) (Q : List Nat) (n : Nat)
    (hp : HasPrefix S Q)
    (hl : S.all (fun P => decide (P.length < n)) = true)
    (hw : n ≤ Q.length) (hb : ∀ a ∈ Q, a ≤ 18) :
    HasPrefix (extendOne S) Q := by
  obtain ⟨P,hP,T,hQ⟩ := hp
  have hshort : P.length < n := of_decide_eq_true ((List.all_eq_true.mp hl) P hP)
  cases T with
  | nil =>
    have hlen : Q.length = P.length := by simpa using congrArg List.length hQ
    omega
  | cons a T =>
    have ham : a ∈ Q := by rw [hQ]; exact List.mem_append_right _ (by simp)
    have ha : a < 19 := by have := hb a ham; omega
    refine ⟨P ++ [a], ?_, T, ?_⟩
    · exact List.mem_flatMap.mpr ⟨P,hP,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩⟩
    · simpa only [List.append_assoc,List.singleton_append] using hQ

#print axioms refresh
end N228RootPrefix1817
