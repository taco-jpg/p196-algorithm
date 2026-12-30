import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase60SeventeenBounds
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase61Triples

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The consecutive actual phase60 and61 edges exclude five target triples.
Both edges use the same physical intermediate word. -/
theorem phases60_61_no_five_triples
    (P R T : List Nat) (b c : Nat)
    (hcases : (b=4 ∧ c=15) ∨ (b=4 ∧ c=18) ∨
      (b=13 ∧ c=6) ∨ (b=13 ∧ c=15) ∨ (b=6 ∧ c=16))
    (h60 : Accept closing60 P R)
    (h61 : Accept closing61 R (15::b::c::T)) : False := by
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix15415_preimage R T h61
    have ht : Accept closing60 P (17::11::17::F) := by simpa only [hR] using h60
    have hb := phase60_prefix1711_third_bound P F 17 ht
    omega
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix15418_preimage R T h61
    have ht : Accept closing60 P (17::11::18::F) := by simpa only [hR] using h60
    have hb := phase60_prefix1711_third_bound P F 18 ht
    omega
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix15136_preimage R T h61
    have ht : Accept closing60 P (17::16::2::F) := by simpa only [hR] using h60
    have hb := phase60_prefix1716_third_lower P F 2 ht
    omega
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix151315_preimage R T h61
    have ht : Accept closing60 P (17::16::7::F) := by simpa only [hR] using h60
    have hb := phase60_prefix1716_third_lower P F 7 ht
    omega
  · obtain ⟨F,bF,hR,hcarry⟩ := phase61_prefix15616_preimage R T h61
    have ht : Accept closing60 P (17::12::17::F) := by simpa only [hR] using h60
    have hb := phase60_prefix1712_third_bound P F 17 ht
    omega

/-- The five triples cannot occur at phase62 of any independent original
lap. This endpoint has no leading-root or fixed-width assumption. -/
theorem first228_no_phase62_five_triples
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (b c : Nat)
    (hcases : (b=4 ∧ c=15) ∨ (b=4 ∧ c=18) ∨
      (b=13 ∧ c=6) ∨ (b=13 ∧ c=15) ∨ (b=6 ∧ c=16))
    (h62 : Q ((76*k.val+214)%228)=15::b::c::T) : False := by
  let s : Nat := (76*k.val+212)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=60 := by dsimp [s]; omega
  have hm1 : (s+1)%76=61 := by dsimp [s]; omega
  have hr : (76*k.val+214)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he60 : Accept closing60 (Q s) (Q (s+1)) := by
    simpa only [hm0,table60,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have he61 : Accept closing61 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table61,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2,
      Nat.add_assoc] using hl (s+1) hs1
  have ht : Q (s+2)=15::b::c::T := by simpa only [hr] using h62
  apply phases60_61_no_five_triples (Q s) (Q (s+1)) T b c hcases he60
  simpa only [ht] using he61

#print axioms phases60_61_no_five_triples
#print axioms first228_no_phase62_five_triples
end N228ClosingPrefix85
