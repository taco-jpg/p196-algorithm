import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate
namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ShortRenewalGate MovingWall N76CycleLift
set_option Elab.async false
/-- Necessary original19..22 left-head restriction, for every suffix. -/
theorem phase19_head_gate (Q : Nat → List Nat) (a : Nat) (T : List Nat)
    (hQ : Q 19 = a::T)
    (hE : ∀ t, 19 ≤ t → t < 23 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    a=11 ∨ a=13 ∨ a=15 ∨ a=17 := by
  by_cases ha : a=11 ∨ a=13 ∨ a=15 ∨ a=17
  · exact ha
  apply False.elim
  have e19 := (table_accept_iff_original 19 (by decide) (Q 19) (Q 20)).mpr (hE 19 (by decide) (by decide))
  have ba : a≤18 := e19.1 a (by simp [hQ])
  have p19 : HasPrefix [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[12],[14],[16],[18]] (Q 19) := by
    refine ⟨[a],?_,T,hQ⟩
    simp only [List.mem_cons,List.not_mem_nil,List.cons.injEq,true_and,and_true,or_false]
    omega
  have p20 := transfer (tableFrame 19) [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[12],[14],[16],[18]] [[0],[1],[2],[5],[6],[9],[10],[13],[14],[17],[18]] _ _ (by decide) (by decide) (by decide) (by decide) p19 e19
  have e20 := (table_accept_iff_original 20 (by decide) (Q 20) (Q 21)).mpr (hE 20 (by decide) (by decide))
  have p21 := transfer (tableFrame 20) [[0],[1],[2],[5],[6],[9],[10],[13],[14],[17],[18]] [[0],[1],[2],[4],[5],[6],[8],[9],[10]] _ _ (by decide) (by decide) (by decide) (by decide) p20 e20
  have e21 := (table_accept_iff_original 21 (by decide) (Q 21) (Q 22)).mpr (hE 21 (by decide) (by decide))
  have p22 := transfer (tableFrame 21) [[0],[1],[2],[4],[5],[6],[8],[9],[10]] [[0],[1],[2],[3],[4],[5],[8],[9],[10],[11],[12],[13],[16],[17],[18]] _ _ (by decide) (by decide) (by decide) (by decide) p21 e21
  have e22 := (table_accept_iff_original 22 (by decide) (Q 22) (Q 23)).mpr (hE 22 (by decide) (by decide))
  have p23 := transfer (tableFrame 22) [[0],[1],[2],[3],[4],[5],[8],[9],[10],[11],[12],[13],[16],[17],[18]] [] _ _ (by decide) (by decide) (by decide) (by decide) p22 e22
  obtain ⟨P,hP,_⟩ := p23
  simp at hP
#print axioms phase19_head_gate
end N76LiteralBridge
