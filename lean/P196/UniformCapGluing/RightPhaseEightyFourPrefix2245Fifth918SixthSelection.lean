import P196.UniformCapGluing.RightPhaseEightyFourPrefix2245Fifth918Carries
import P196.UniformCapGluing.RightPhaseEightySixPrefix881399SixthSmallCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The existing actual85 sixth lower bound is pulled back through the
original actual84 sixth high-pair equation. Fifth9 forces sixth5..9
(with zero remaining carry at sixth9); fifth18 forces sixth5..8
with drop5 carry0 or sixth14..18 with drop5 carry1.
Global width6 is derived by the existing actual84 necessary-carries API.
Five unchanged routine support copies receive zero new mathematical credit.
-/
namespace N76RightPhaseEightyFourPrefix2245Fifth918SixthSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_six (V : List Nat) (hv : 6≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::coeff V 5::V.drop 6 := by
  match V with
  | a::b::c::d::e::f::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv

private theorem padded_six_bound (u : Nat) (V : List Nat) (hw : 6≤V.length) :
    7<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem ninth_scalar (s g v : Nat)
    (hg : g≤1) (zero : (s+g)/10=0)
    (step : highPairValue 9 s 0 g=v) (lower : 14≤v) :
    5≤s ∧ s≤9 ∧ (s=9 → g=0) := by
  have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 := by omega
  have gg : g=0 ∨ g=1 := by omega
  rcases ss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases gg with rfl | rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] at zero step <;> omega

private theorem eighteenth_scalar (s g v : Nat)
    (hs : s≤18) (hg : g≤1)
    (step : highPairValue 18 s 0 g=v) (lower : 14≤v) :
    (5≤s ∧ s≤8 ∧ (s+g)/10=0) ∨
      (14≤s ∧ s≤18 ∧ (s+g)/10=1) := by
  have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by omega
  have gg : g=0 ∨ g=1 := by omega
  rcases ss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases gg with rfl | rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] at step <;> omega

theorem right228_phase84_prefix2245_fifth9or18_sixth_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=4) (d84 : coeff (R 84) 3=5)
    (f84 : coeff (R 84) 4=9 ∨ coeff (R 84) 4=18) :
    (coeff (R 84) 4=9 →
      5≤coeff (R 84) 5 ∧ coeff (R 84) 5≤9 ∧
      (coeff (R 84) 5=9 →
        exitCarry ((R 84).drop 6).reverse (tableFrame 8).highIn=0)) ∧
    (coeff (R 84) 4=18 →
      (5≤coeff (R 84) 5 ∧ coeff (R 84) 5≤8 ∧
        exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn=0) ∨
      (14≤coeff (R 84) 5 ∧ coeff (R 84) 5≤18 ∧
        exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn=1)) := by
  obtain ⟨hw6,zero84_if_nine,a85,b85,c85,d85,f85,_one85,
    _a86,_b86,_c86,_d86,_f86⟩ :=
    N76RightPhaseEightyFourPrefix2245Fifth918Carries.right228_phase84_prefix2245_fifth9or18_necessary_carries
      R h a84 b84 c84 d84 f84
  have lower85 :=
    N76RightPhaseEightySixPrefix881399SixthSmallCut.right228_phase85_prefix446914_sixth_lower
      R h a85 b85 c85 d85 f85
  let G84 := exitCarry ((R 84).drop 6).reverse (tableFrame 8).highIn
  let K84 := exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn
  have gb84 : G84≤1 := actual_suffix_bound R h (84 : Fin 228) 6
  have row84 := split_six (R 84) (hw6 (84 : Fin 228))
  have tail84 : (R 84).drop 5=coeff (R 84) 5::(R 84).drop 6 :=
    congrArg (fun V : List Nat => V.drop 5) row84
  have carry84 : K84=(coeff (R 84) 5+G84)/10 := by
    change exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn=
      (coeff (R 84) 5+exitCarry ((R 84).drop 6).reverse (tableFrame 8).highIn)/10
    rw [tail84,reverse_exit]
  have mem84 : coeff (R 84) 5∈(R 84).drop 5 := by
    rw [tail84]
    simp
  have bound84 := (h 84 (by decide)).1 (coeff (R 84) 5)
    (by simp [List.mem_of_mem_drop mem84])
  have sb84 : coeff (R 84) 5≤18 := by omega
  rw [a84,b84,c84,d84] at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  rw [row84] at edge84
  have out85 := actual_high_value (tableFrame 8) [2,2,2,2,4,5]
    ((R 84).drop 6) ([4,4]++R 85)
    (coeff (R 84) 4) (coeff (R 84) 5) 0 2 4 7
    rfl rfl (padded_six_bound 4 (R 85) (hw6 (85 : Fin 228))) edge84
  change highPairValue (coeff (R 84) 4) (coeff (R 84) 5) 0 G84=
    coeff (R 85) 5 at out85
  constructor
  · intro nine84
    have zero84 : K84=0 := zero84_if_nine nine84
    have scalar85 := out85
    rw [nine84] at scalar85
    exact ninth_scalar (coeff (R 84) 5) G84 (coeff (R 85) 5)
      gb84 (by omega) scalar85 lower85
  · intro eighteen84
    have scalar85 := out85
    rw [eighteen84] at scalar85
    have selected := eighteenth_scalar
      (coeff (R 84) 5) G84 (coeff (R 85) 5) sb84 gb84 scalar85 lower85
    change (5≤coeff (R 84) 5 ∧ coeff (R 84) 5≤8 ∧ K84=0) ∨
      (14≤coeff (R 84) 5 ∧ coeff (R 84) 5≤18 ∧ K84=1)
    rw [carry84]
    exact selected

#print axioms right228_phase84_prefix2245_fifth9or18_sixth_selection
end N76RightPhaseEightyFourPrefix2245Fifth918SixthSelection
