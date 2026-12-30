import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_0.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_1.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_2.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_3.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_4.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_5.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_6.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_7.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_8.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_9.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_10.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_11.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_12.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_13.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_15.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_16.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_17.Basic
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_18.Basic

namespace N228RootPrefix17413
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Full physical windows, including the target-side border. -/
theorem short_window0_checked :
    frameWindow (tableFrame 0) [17,4,13] = [12,12,8,5] := by
  decide +kernel

theorem short_window1_checked :
    frameWindow (tableFrame 1) [12,12,8] = [6,5,17,10] := by
  decide +kernel

theorem short_window2_checked :
    frameWindow (tableFrame 2) [6,5,17] = [10,11,13,9] := by
  decide +kernel

/-- The exact three-cell source fixes its next two whole words. The third
actual edge has right border9, whereas the original frame requires2. -/
theorem no_literal_exact_three (Q : Nat → List Nat)
    (hroot : Q 0 = [17,4,13])
    (hE : ∀ t, t < 3 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hW0 := (hE 0 (by decide)).2.2.1
  rw [hroot,short_window0_checked] at hW0
  change [12,12,8] ++ [5] = Q 1 ++ [5] at hW0
  have h1 : Q 1 = [12,12,8] := (List.append_cancel_right hW0).symm
  have hW1 := (hE 1 (by decide)).2.2.1
  rw [h1,short_window1_checked] at hW1
  change [6,5,17] ++ [10] = Q 2 ++ [10] at hW1
  have h2 : Q 2 = [6,5,17] := (List.append_cancel_right hW1).symm
  have hW2 := (hE 2 (by decide)).2.2.1
  rw [h2,short_window2_checked] at hW2
  change [10,11,13,9] = Q 3 ++ [2] at hW2
  have hr := congrArg List.reverse hW2
  rw [List.reverse_append] at hr
  have hh := congrArg (fun L : List Nat => L.headD 0) hr
  change (9 : Nat) = 2 at hh
  omega

/-- The three exact edges belong to the same independently indexed lap. -/
theorem first228_no_exact_three (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    Q (76*k.val) ≠ [17,4,13] := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_exact_three (fun i => Q (76*k.val+i))
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- This is a composition of the nineteen original-root exclusions. -/
theorem first228_no_fourth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (a : Nat) (T : List Nat)
    (ha : a ≤ 18) : Q (76*k.val) ≠ [17,4,13,a] ++ T := by
  intro hroot
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact N228RootPrefix174130.first228_no_prefix174130 Q h k T hroot
  · exact N228RootPrefix174131.first228_no_prefix174131 Q h k T hroot
  · exact N228RootPrefix174132.first228_no_prefix174132 Q h k T hroot
  · exact N228RootPrefix174133.first228_no_prefix174133 Q h k T hroot
  · exact N228RootPrefix174134.first228_no_prefix174134 Q h k T hroot
  · exact N228RootPrefix174135.first228_no_prefix174135 Q h k T hroot
  · exact N228RootPrefix174136.first228_no_prefix174136 Q h k T hroot
  · exact N228RootPrefix174137.first228_no_prefix174137 Q h k T hroot
  · exact N228RootPrefix174138.first228_no_prefix174138 Q h k T hroot
  · exact N228RootPrefix174139.first228_no_prefix174139 Q h k T hroot
  · exact N228RootPrefix1741310.first228_no_prefix1741310 Q h k T hroot
  · exact N228RootPrefix1741311.first228_no_prefix1741311 Q h k T hroot
  · exact N228RootPrefix1741312.first228_no_prefix1741312 Q h k T hroot
  · exact N228RootPrefix1741313.first228_no_prefix1741313 Q h k T hroot
  · exact N228RootPrefix1741314.first228_no_prefix1741314 Q h k T hroot
  · exact N228RootPrefix1741315.first228_no_prefix1741315 Q h k T hroot
  · exact N228RootPrefix1741316.first228_no_prefix1741316 Q h k T hroot
  · exact N228RootPrefix1741317.first228_no_prefix1741317 Q h k T hroot
  · exact N228RootPrefix1741318.first228_no_prefix1741318 Q h k T hroot

/-- No width premise is assumed. The empty suffix is the exact three-cell
case; otherwise the actual outgoing Accept bounds the fourth coefficient.
Roots0,76,152 remain independent physical words throughout. -/
theorem first228_no_prefix17413 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13] ++ T := by
  intro hroot
  cases T with
  | nil =>
      exact first228_no_exact_three Q h k
        (by simpa only [List.append_nil] using hroot)
  | cons a T =>
      have hl := (literal_first228_iff_original Q).mpr h
      have hk : 76*k.val < 228 := by omega
      have hb : bounded (Q (76*k.val)) := by
        simpa only [Nat.mod_eq_of_lt hk] using (hl (76*k.val) hk).1
      have ha : a ≤ 18 := hb a (by rw [hroot]; simp)
      change Q (76*k.val) = [17,4,13,a] ++ T at hroot
      exact first228_no_fourth Q h k a T ha hroot

#print axioms short_window0_checked
#print axioms short_window1_checked
#print axioms short_window2_checked
#print axioms no_literal_exact_three
#print axioms first228_no_exact_three
#print axioms first228_no_fourth
#print axioms first228_no_prefix17413
end N228RootPrefix17413
