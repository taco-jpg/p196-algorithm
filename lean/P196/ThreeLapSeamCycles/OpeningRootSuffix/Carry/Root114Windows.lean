import P196.ThreeLapSeamCycles.OpeningRootSuffix.Carry.Root114Finite

/-! Compose the seven checked suffix projections with complete physical
windows. Each row retains its actual prefix and its own actual inlet.
Only the existing even_step/odd_step bridge supplies prefix carries.
No candidate suffix is asserted to extend to a cap or a returned orbit.
-/
namespace N76RootSuffixCarry.Root114Windows

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Finite

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The seven complete opening windows, before any suffix projection. -/
structure OpeningWindows (X : Nat → List Nat) (C J : Nat → Nat) : Prop where
  source_bounded : ∀ t, t<7 → bounded (X t)
  low_binary : ∀ t, t<7 → C t≤1
  window0 : window (X 0) (C 0) 1 [exitCarry (X 0) (C 0)] [J 0] [] =
    X 1++[5]
  window1 : window (X 1) (C 1) 0 [5+exitCarry (X 1) (C 1)] [] [5] =
    X 2++[10]
  window2 : window (X 2) (C 2) 1 [exitCarry (X 2) (C 2)] [J 2] [] =
    X 3++[2]
  window3 : window (X 3) (C 3) 0 [2+exitCarry (X 3) (C 3)] [] [2] =
    X 4++[4]
  window4 : window (X 4) (C 4) 0 [4+exitCarry (X 4) (C 4)] [J 4] [] =
    X 5++[5]
  window5 : window (X 5) (C 5) 0 [5+exitCarry (X 5) (C 5)] [] [5] =
    X 6++[10]
  window6 : window (X 6) (C 6) 1 [exitCarry (X 6) (C 6)] [J 6] [] =
    X 7++[5]

/-- An arbitrary bounded actual prefix cannot repair a rejected fourth
coefficient. All seven source rows and all seven prefix carries are kept. -/
theorem seven_window_options (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (d : Nat)
    (hroot : X 0=P++[d,1,1,4]) : d∈[0,4,5,13,14] := by
  by_cases hgood : d∈[0,4,5,13,14]
  · exact hgood
  apply False.elim
  have hb0 : bounded (P++[d,1,1,4]) := by
    rw [←hroot]
    exact h.source_bounded 0 (by decide)
  have hd : d≤18 := hb0 d (by simp)
  let df : Fin 19 := ⟨d,by omega⟩
  have hw0 := h.window0
  rw [hroot] at hw0
  have ht1 := even_step P [d,1,1,4] (X 1) (C 0) 1 0 (J 0) 5
    (h.low_binary 0 (by decide)) hb0 (by simp) (by simpa using hw0)
    tails1 (fun c => check0 df c hgood)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := check1 S hS
  have hw1 := h.window1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by
    rw [←hX1]
    exact h.source_bounded 1 (by decide)
  have ht2 := odd_step P1 S (X 2) (C 1) 5
    (h.low_binary 1 (by decide)) hb1 (by simpa using hw1) tails2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := check2 S hS
  have hw2 := h.window2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by
    rw [←hX2]
    exact h.source_bounded 2 (by decide)
  have ht3 := even_step P2 S (X 3) (C 2) 1 0 (J 2) 2
    (h.low_binary 2 (by decide)) hb2 hc2.1 (by simpa using hw2) tails3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := check3 S hS
  have hw3 := h.window3
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by
    rw [←hX3]
    exact h.source_bounded 3 (by decide)
  have ht4 := odd_step P3 S (X 4) (C 3) 2
    (h.low_binary 3 (by decide)) hb3 (by simpa using hw3) tails4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := check4 S hS
  have hw4 := h.window4
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by
    rw [←hX4]
    exact h.source_bounded 4 (by decide)
  have ht5 := even_step P4 S (X 5) (C 4) 0 4 (J 4) 5
    (h.low_binary 4 (by decide)) hb4 hc4.1 (by simpa using hw4) tails5 hc4.2
  obtain ⟨S,hS,P5,hX5⟩ := ht5
  have hc5 := check5 S hS
  have hw5 := h.window5
  rw [hX5] at hw5
  have hb5 : bounded (P5++S) := by
    rw [←hX5]
    exact h.source_bounded 5 (by decide)
  have ht6 := odd_step P5 S (X 6) (C 5) 5
    (h.low_binary 5 (by decide)) hb5 (by simpa using hw5) tails6 hc5.2
  obtain ⟨S,hS,P6,hX6⟩ := ht6
  have hc6 := check6 S hS
  have hw6 := h.window6
  rw [hX6] at hw6
  have hb6 : bounded (P6++S) := by
    rw [←hX6]
    exact h.source_bounded 6 (by decide)
  have ht7 := even_step P6 S (X 7) (C 6) 1 0 (J 6) 5
    (h.low_binary 6 (by decide)) hb6 hc6.1 (by simpa using hw6) tails7 hc6.2
  obtain ⟨S,hS,_,_⟩ := ht7
  exact List.not_mem_nil hS

#print axioms seven_window_options
end N76RootSuffixCarry.Root114Windows

