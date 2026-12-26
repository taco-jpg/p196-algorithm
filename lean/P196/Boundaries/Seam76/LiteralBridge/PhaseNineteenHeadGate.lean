import P196.Boundaries.Seam76.LiteralBridge.Adapter
import P196.Boundaries.Seam152.CarrySeparation.ShortRenewalGate
namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ShortRenewalGate MovingWall N76CycleLift
set_option Elab.async false
/-- A phase16 leading2 cannot pass all four original edges16..19,
independently of the remaining word and its width. -/
theorem phase16_head2_obstruction (Q : Nat → List Nat) (T : List Nat)
    (hQ : Q 16 = 2::T)
    (hE : ∀ t, 16 ≤ t → t < 20 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) : False := by
  have p16 : HasPrefix [[2]] (Q 16) := by
    refine ⟨[2],by simp,T,?_⟩
    exact hQ
  have a16 := (table_accept_iff_original 16 (by decide) (Q 16) (Q 17)).mpr (hE 16 (by decide) (by decide))
  have p17 := transfer (tableFrame 16) [[2]] [[5]] _ _ (by decide) (by decide) (by decide) (by decide) p16 a16
  have a17 := (table_accept_iff_original 17 (by decide) (Q 17) (Q 18)).mpr (hE 17 (by decide) (by decide))
  have p18 := transfer (tableFrame 17) [[5]] [[11],[12]] _ _ (by decide) (by decide) (by decide) (by decide) p17 a17
  have a18 := (table_accept_iff_original 18 (by decide) (Q 18) (Q 19)).mpr (hE 18 (by decide) (by decide))
  have p19 := transfer (tableFrame 18) [[11],[12]] [[5],[6]] _ _ (by decide) (by decide) (by decide) (by decide) p18 a18
  have a19 := (table_accept_iff_original 19 (by decide) (Q 19) (Q 20)).mpr (hE 19 (by decide) (by decide))
  have p20 := transfer (tableFrame 19) [[5],[6]] [] _ _ (by decide) (by decide) (by decide) (by decide) p19 a19
  obtain ⟨P,hP,_⟩ := p20
  simp at hP
#print axioms phase16_head2_obstruction
end N76LiteralBridge
