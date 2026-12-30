import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPrefix174
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Each root retains its own actual incoming closing pair. -/
theorem first228_prefix174_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::4::T) :
    ∃ z U, T=z::U ∧ 9≤z := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_prefix174_next (Q s) (Q (s+1)) T h74 h75

theorem first228_prefix174_third_ge_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z : Nat) (U : List Nat)
    (hroot : Q (76*k.val)=[17,4,z]++U) : 9≤z := by
  obtain ⟨v,V,hT,hv⟩ := first228_prefix174_shape Q h k (z::U) hroot
  have hz : z=v := (List.cons.inj hT).1
  simpa only [hz] using hv

#print axioms first228_prefix174_shape
#print axioms first228_prefix174_third_ge_nine
end N228ClosingPrefix174
