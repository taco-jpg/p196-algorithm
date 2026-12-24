import P196.PeriodicCapReturn.LeftRootSixteen.Core
import P196.N228SpatialThreeBulk.Caps

/-! The original684 predicate supplies the leading-pair restriction at all
nine frame-zero rows. No cap rows are identified. Only the first sixteen
edges after each displayed row are used, inside the complete return premise. -/
namespace PeriodicCapReturn.LeftRootSixteen
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing N228SpatialThreeBulk

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_left_root_pair684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>tile t s) P)
    (hroot : 2≤(P 0).length) :
    (P 0).take 2∈rootPairs :=
  returning_left_root_pair 684 (by decide) (fun t=>tile t s)
    (fun _=>rfl) P h hroot

/-- All nine original-clock lap roots satisfy the same necessary domain.
The free suffix can differ at every one of the684 independent rows. -/
theorem returning_left_lap_pair684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>tile t s) P)
    (hroot : 2≤(P 0).length) (r : Fin 9) :
    (P (76*r.val)).take 2∈rootPairs := by
  have hf (t : Nat) :
      ResetTiles.leftFrameAt (fun u=>tile (76*r.val+u) s) t =
        ResetTiles.leftFrameAt (fun u=>tile u s) (76*r.val+t) := by
    have hm : (76*r.val+t)%76=t%76 := by omega
    simp only [ResetTiles.leftFrameAt,hm,Nat.add_assoc]
  have hw : ∀ t, t≤16 → 2≤(P (76*r.val+t)).length := by
    intro t ht
    have he := Dynamics.left_caps_constant_width 684 (fun u=>tile u s)
      (fun _=>rfl) P h (76*r.val+t) (by omega)
    rw [he]
    exact hroot
  have he : ∀ t, t<16 →
      Accept (ResetTiles.leftFrameAt (fun u=>tile (76*r.val+u) s) t)
        (P (76*r.val+t)++(tile (76*r.val+t) s).word)
        (P (76*r.val+(t+1))++(tile (76*r.val+(t+1)) s).word) := by
    intro t ht
    have ha := h (76*r.val+t) (by omega)
    have hm : (76*r.val+(t+1))%684=76*r.val+(t+1) := Nat.mod_eq_of_lt (by omega)
    rw [hf]
    simpa only [hm,Nat.add_assoc] using ha
  have hr := root_pair_of_sixteen_edges (fun u=>tile (76*r.val+u) s)
    (fun t=>P (76*r.val+t)) hw he
  simpa only [Nat.add_zero] using hr

theorem checked_left_lap_pair684 (s : Nat) (left right : List (List Nat))
    (h : PeriodicCapReturn.capsB 684 (fun t=>tile t s) left right=true)
    (hroot : 2≤(left.getD 0 []).length) (r : Fin 9) :
    (left.getD (76*r.val) []).take 2∈rootPairs :=
  returning_left_lap_pair684 s (fun t=>left.getD t [])
    (PeriodicCapReturn.capsB_sound 684 (fun t=>tile t s) left right h).1 hroot r

#print axioms returning_left_root_pair684
#print axioms returning_left_lap_pair684
#print axioms checked_left_lap_pair684
end PeriodicCapReturn.LeftRootSixteen
