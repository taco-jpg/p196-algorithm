import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Opening
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.StrictEven
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14_18.Basic

namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open N152CarrySeparation NeutralRunInverse N228ClosingPrefix N228ClosingPrefix174

/-- The four-cell word has no genuine closingOdd predecessor. -/
theorem no_exact_four (Z : List Nat)
    (h : Accept closingOdd Z [17,4,13,14]) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z [14] h
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    rw [aligned_cons] at wD
    have hn := congrArg List.length wD
    simp only [List.cons_append,List.length_cons,List.length_append,List.length_nil] at hn
    omega

/-- At width five, the actual final border fixes the fifth coefficient4. -/
theorem exact_five_last_four (Z : List Nat) (w : Nat)
    (h : Accept closingOdd Z [17,4,13,14,w]) : w=4 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z [14,w] h
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    cases E with
    | nil =>
      simp [exitCarry] at gD
      simp [NeutralRunInverse.aligned,digits,exitCarry,gD] at wD
      omega
    | cons f F =>
      rw [aligned_cons,aligned_cons] at wD
      have hn := congrArg List.length wD
      simp only [List.cons_append,List.length_cons,List.length_append,List.length_nil] at hn
      omega

/-- Whole fourth14 exclusion, with arbitrary suffix and no width premise.
The three original lap roots are indexed independently. -/
theorem first228_no_prefix1741314 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,14]++T := by
  intro hroot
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
  have hr : 76*k.val<228 := by omega
  have hr1 : 76*k.val+1<228 := by omega
  have hm0 : (76*k.val)%76=0 := by omega
  have hOpen : Accept (tableFrame 0) (Q (76*k.val)) (Q (76*k.val+1)) := by
    simpa only [hm0,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr1] using hl (76*k.val) hr
  rw [hroot] at h75
  cases T with
  | nil => exact no_exact_four (Q (s+1)) h75
  | cons w U =>
    cases U with
    | nil =>
      have hw := exact_five_last_four (Q (s+1)) w h75
      subst w
      exact first228_no_fifth_four Q h k [] (by simpa using hroot)
    | cons u U =>
      have hlow := first228_prefix17413_even_strict Q h k 7 w u U
        (by decide) (by decide) (by simpa using hroot)
      have hw : w≤18 := hOpen.1 w (by rw [hroot]; simp)
      by_cases he : w=18
      · subst w
        exact N228RootPrefix174131418.first228_no_prefix174131418 Q h k (u::U)
          (by simpa using hroot)
      · exact first228_no_remaining Q h k w (u::U) (by omega) (by omega)
          (by simpa using hroot)

#print axioms no_exact_four
#print axioms exact_five_last_four
#print axioms first228_no_prefix1741314
end N228RootPrefix1741314
