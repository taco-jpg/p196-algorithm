import P196.UniformCapGluing.RightPrefixFour
import P196.UniformCapGluing.RightPrefixThreeApplication

namespace N76RightPrefixFour
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_five (W : List Nat) (hw : 5≤W.length) :
    ∃ T, W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::coeff W 4::T := by
  match W with
  | a::b::q::r::e::T => exact ⟨T,rfl⟩
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw
  | [_,_,_,_] => simp at hw

/-- All original228 edges supply coherent four-cell windows, including
227→0. The scalar rotation is arbitrary; cap widths may vary above4. -/
theorem right228_prefix4_orbit (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (hw : ∀ p : Fin 228, 5≤(R p).length) :
    ∀ t : Fin 228,
      LocalEdge4 (Six.high t) (Six.moving t) (sixValue rotation t.val)
        (coeff (R t) 0) (coeff (R t) 1) (coeff (R t) 2) (coeff (R t) 3)
        (coeff (R (nextPhase t)) 0) (coeff (R (nextPhase t)) 1)
        (coeff (R (nextPhase t)) 2) (coeff (R (nextPhase t)) 3) := by
  intro t
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let d := (u+u/10)%10
  obtain ⟨T,hA⟩ := first_five (R t) (hw t)
  obtain ⟨Z,hZ⟩ := first_five (R tn) (hw tn)
  have edge := h t.val t.isLt
  change Accept (rightFrame f (u/10) d (sixValue rotation tn.val))
    ([u,u]++R t) ([sixValue rotation tn.val,sixValue rotation tn.val]++R tn)
      at edge
  have hn : sixValue rotation tn.val=d+d := six_next228 rotation t.val
  rw [hn,hA,hZ] at edge
  have geometry := original_prefix_geometry t
  exact accepted_right_local4_edge f (Six.high t) (Six.moving t) u
    (coeff (R t) 0) (coeff (R t) 1) (coeff (R t) 2) (coeff (R t) 3) (coeff (R t) 4)
    (coeff (R tn) 0) (coeff (R tn) 1) (coeff (R tn) 2) (coeff (R tn) 3)
    T (coeff (R tn) 4::Z) (six_bound rotation t.val)
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    (fun k hk => six_reset rotation t.val k hk)
    geometry.1 geometry.2 edge

#print axioms right228_prefix4_orbit
end N76RightPrefixFour

