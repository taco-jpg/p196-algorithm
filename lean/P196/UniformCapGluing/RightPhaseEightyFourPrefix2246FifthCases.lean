import P196.UniformCapGluing.RightPhaseEightySevenPrefix1616125Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original84 prefix[2,2,4,6] forces original85 drop-four exit zero
by the separate original87 cut. Keeping the physical fifth coefficient
then restricts original84 fifth to0..3 or10..12. At the two upper
endpoints3/12, original85 fifth is9 and its actual drop-five exit is0.
All suffixes are actual row tails. Independent all-row width5 is explicit.
Copied support and the reused later obstruction receive no repeated credit.
-/
namespace N76RightPhaseEightyFourPrefix2246FifthCases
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high_six_zero_next_exit
    (f g y j : Nat) (hf : f≤18) (hg : g≤1)
    (hout : highPairValue 6 f 0 g=y) (hexit : (y+j)/10=0) :
    (f≤3 ∨ (10≤f ∧ f≤12)) ∧
      ((f=3 ∨ f=12) → y=9 ∧ j=0) := by
  have qb : (f+g)/10≤1 := by omega
  have rem : (6+(f+g)/10)%10=6+(f+g)/10 :=
    Nat.mod_eq_of_lt (by omega)
  change f%10+(6+(f+g)/10)%10=y at hout
  rw [rem] at hout
  constructor
  · omega
  · intro he
    rcases he with he|he <;> constructor <;> omega

theorem right228_phase84_prefix2246_fifth_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw5 : ∀ p : Fin 228,5≤(R p).length)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=4) (d84 : coeff (R 84) 3=6) :
    (coeff (R 84) 4≤3 ∨
      (10≤coeff (R 84) 4 ∧ coeff (R 84) 4≤12)) ∧
    ((coeff (R 84) 4=3 ∨ coeff (R 84) 4=12) →
      coeff (R 85) 4=9 ∧
      exitCarry ((R 85).drop 5).reverse (tableFrame 9).highIn=0) := by
  have hw4 (p : Fin 228) : 4≤(R p).length :=
    Nat.le_trans (by decide : 4≤5) (hw5 p)
  have zero85 :=
    N76RightPhaseEightySevenPrefix1616125Cut.right228_phase84_prefix2246_zero_fourth85
      R h hw4 a84 b84 c84 d84
  let F := fun t : Nat => coeff (R t) 4
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have rel85 := fifth_exit (R 85) (hw5 (85 : Fin 228)) (tableFrame 9).highIn
  rw [zero85] at rel85
  have outputExit : (F 85+G 85)/10=0 := rel85.symm
  have row84 := split_five (R 84) (hw5 (84 : Fin 228))
  rw [a84,b84,c84,d84] at row84
  change R 84=2::2::4::6::F 84::(R 84).drop 5 at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  have f84bound : F 84≤18 := by
    apply edge84.1 (F 84)
    rw [row84]
    simp
  rw [row84] at edge84
  have fifth85 := actual_high_value (tableFrame 8) [2,2,2,2,4]
    ((R 84).drop 5) ([4,4]++R 85) 6 (F 84) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 85) (hw5 (85 : Fin 228))) edge84
  change highPairValue 6 (F 84) 0 (G 84)=F 85 at fifth85
  have g84bound : G 84≤1 := actual_suffix_bound R h (84 : Fin 228) 5
  exact high_six_zero_next_exit (F 84) (G 84) (F 85) (G 85)
    f84bound g84bound fifth85 outputExit

#print axioms right228_phase84_prefix2246_fifth_cases
end N76RightPhaseEightyFourPrefix2246FifthCases
