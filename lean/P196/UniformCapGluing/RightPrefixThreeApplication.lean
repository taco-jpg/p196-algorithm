import P196.UniformCapGluing.RightPrefixThree
import P196.UniformCapGluing.RightInteriorCoherenceApplication

/-! Consume the accepted three-cell physical prefix theorem on all228
original transitions. The actual modulo228 successor, complete original
right-cap acceptance, and arbitrary scalar rotation are retained. No
constant-width or half-period identification is imposed. -/
namespace N76RightPrefixThree
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_four (W : List Nat) (hw : 4≤W.length) :
    ∃ T, W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::T := by
  match W with
  | a::b::q::e::T => exact ⟨T,rfl⟩
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

/-- Every actual original edge, including227→0, supplies the coherent
three-cell prefix relation. Widths may vary, provided all are at least4. -/
theorem right228_prefix3_orbit (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (hw : ∀ p : Fin 228, 4≤(R p).length) :
    ∀ t : Fin 228,
      LocalEdge3 (Six.high t) (Six.moving t) (sixValue rotation t.val)
        (coeff (R t) 0) (coeff (R t) 1) (coeff (R t) 2)
        (coeff (R (nextPhase t)) 0) (coeff (R (nextPhase t)) 1)
        (coeff (R (nextPhase t)) 2) := by
  intro t
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let d := (u+u/10)%10
  obtain ⟨T,hA⟩ := first_four (R t) (hw t)
  obtain ⟨Z,hZ⟩ := first_four (R tn) (hw tn)
  have edge := h t.val t.isLt
  change Accept (rightFrame f (u/10) d (sixValue rotation tn.val))
    ([u,u]++R t) ([sixValue rotation tn.val,sixValue rotation tn.val]++R tn)
      at edge
  have hn : sixValue rotation tn.val=d+d := six_next228 rotation t.val
  rw [hn,hA,hZ] at edge
  have geometry := original_prefix_geometry t
  exact accepted_right_local3_edge f (Six.high t) (Six.moving t) u
    (coeff (R t) 0) (coeff (R t) 1) (coeff (R t) 2) (coeff (R t) 3)
    (coeff (R tn) 0) (coeff (R tn) 1) (coeff (R tn) 2)
    T (coeff (R tn) 3::Z) (six_bound rotation t.val)
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    (fun k hk => six_reset rotation t.val k hk)
    geometry.1 geometry.2 edge

#print axioms right228_prefix3_orbit
end N76RightPrefixThree
