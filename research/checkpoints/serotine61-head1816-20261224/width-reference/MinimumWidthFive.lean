import P196.N228ClosingHead18.MinimumWidthFour
import P196.N76WidthFourExclusion.WidthFourExclusion

namespace N228ClosingHead18
open MovingWall N76CycleLift N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Reuse the published seven-edge exclusion at each actual independent lap.
No finite case or transition computation is repeated. -/
theorem first228_root_width_ne_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    (Q (76*k.val)).length ≠ 4 := by
  intro hw
  have hl := (literal_first228_iff_original Q).mpr h
  apply N76Construction.WidthFour.width_four_seven_steps_impossible
    (fun i => Q (76*k.val+i)) (by simpa only [Nat.add_zero] using hw)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have ht' : 76*k.val+i+1<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  have ha :
      N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Accept
        (tableFrame i) (Q (76*k.val+i)) (Q (76*k.val+(i+1))) := by
    simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he
  exact (table_accept_iff_original i (by omega) _ _).mp ha

/-- The head18 width-four interface and the already checked global width-four
exclusion supply a fifth physical cell. This is only a composition. -/
theorem first228_head18_width_at_least_five (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) : 5≤(Q (76*k.val)).length := by
  have h4 := first228_head18_width_at_least_four Q h k T hroot
  have hn := first228_root_width_ne_four Q h k
  omega

#print axioms first228_root_width_ne_four
#print axioms first228_head18_width_at_least_five
end N228ClosingHead18
