import P196.UniformCapGluing.RightPhaseEightySixPrefix88139FifthSmallCut
import P196.UniformCapGluing.RightPhaseEightySixPrefix88139Fifth1011Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual84[2,2,4,5,F9or18] forces actual85[4,4,6,9,14],
then actual86[8,8,13,9,9], actual85 drop5 carry1 and global width6.
The F84=9 subcase additionally has actual84 drop5 carry0.
The fifth15 branch is excluded by the new86 fifth10/11 argument.
Seven routine copied support declarations receive zero repeated credit.
-/
namespace N76RightPhaseEightyFourPrefix2245Fifth918Carries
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

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem high_five
    (f : CapFrame) (u a b c d e l x v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 5≤Z.length)
    (he : Accept (rightFrame f l x v)
      (u::u::a::b::c::d::e::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+(d+(e+k)/10)/10)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+(d+(e+k)/10)/10)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) ((d+(e+k)/10)/10)=coeff Z 2 ∧
    highPairValue c d (exitCarry [u,u,a,b] l) ((e+k)/10)=coeff Z 3 ∧
    highPairValue d e (exitCarry [u,u,a,b,c] l) k=coeff Z 4 := by
  have bound := padded_five_bound v Z hz
  have h0 := actual_high_value f [u] (b::c::d::e::T) ([v,v]++Z)
    u a l x v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::d::e::T) ([v,v]++Z)
    a b l x v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] (d::e::T) ([v,v]++Z)
    b c l x v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    (by omega) he
  have h3 := actual_high_value f [u,u,a,b] (e::T) ([v,v]++Z)
    c d l x v 5 hh
    (by simpa only [hm] using (show ([u,u,a,b] : List Nat).length+1=0+5 from rfl))
    (by omega) he
  have h4 := actual_high_value f [u,u,a,b,c] T ([v,v]++Z)
    d e l x v 6 hh
    (by simpa only [hm] using (show ([u,u,a,b,c] : List Nat).length+1=0+6 from rfl))
    bound he
  rw [reverse_exit,reverse_exit,reverse_exit,reverse_exit] at h0
  rw [reverse_exit,reverse_exit,reverse_exit] at h1
  rw [reverse_exit,reverse_exit] at h2
  rw [reverse_exit] at h3
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem nonzero_fifth_width (V : List Nat)
    (hf : 0<coeff V 4) : 5≤V.length := by
  match V with
  | a::b::c::d::e::T =>
      simp only [List.length_cons]
      omega
  | [] => simp [coeff] at hf
  | [_] => simp [coeff] at hf
  | [_,_] => simp [coeff] at hf
  | [_,_,_] => simp [coeff] at hf
  | [_,_,_,_] => simp [coeff] at hf

private theorem original84_scalar
    (f k a b c d e : Nat) (hk : k≤1) (ff : f=9 ∨ f=18)
    (steps :
      highPairValue 2 2 0 ((2+(4+(5+(f+k)/10)/10)/10)/10)=a ∧
      highPairValue 2 2 0 ((4+(5+(f+k)/10)/10)/10)=b ∧
      highPairValue 2 4 0 ((5+(f+k)/10)/10)=c ∧
      highPairValue 4 5 0 ((f+k)/10)=d ∧
      highPairValue 5 f 0 k=e) :
    a=4 ∧ b=4 ∧ c=6 ∧ d=9 ∧
      ((e=14 ∧ (f=18 ∨ k=0)) ∨ (e=15 ∧ f=9 ∧ k=1)) := by
  have kk : k=0 ∨ k=1 := by omega
  rcases ff with rfl | rfl <;> rcases kk with rfl | rfl <;>
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add] at steps <;> omega

theorem right228_phase84_prefix2245_fifth9or18_necessary_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (a84 : coeff (R 84) 0=2) (b84 : coeff (R 84) 1=2)
    (c84 : coeff (R 84) 2=4) (d84 : coeff (R 84) 3=5)
    (f84 : coeff (R 84) 4=9 ∨ coeff (R 84) 4=18) :
    (∀ p : Fin 228,6≤(R p).length) ∧
    (coeff (R 84) 4=9 →
      exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn=0) ∧
    coeff (R 85) 0=4 ∧ coeff (R 85) 1=4 ∧
    coeff (R 85) 2=6 ∧ coeff (R 85) 3=9 ∧ coeff (R 85) 4=14 ∧
    exitCarry ((R 85).drop 5).reverse (tableFrame 9).highIn=1 ∧
    coeff (R 86) 0=8 ∧ coeff (R 86) 1=8 ∧
    coeff (R 86) 2=13 ∧ coeff (R 86) 3=9 ∧ coeff (R 86) 4=9 := by
  have positive84 : 0<coeff (R 84) 4 := by omega
  have local5 : 5≤(R 84).length := nonzero_fifth_width (R 84) positive84
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (84 : Fin 228) 5 local5
  let K84 := exitCarry ((R 84).drop 5).reverse (tableFrame 8).highIn
  have kb84 : K84≤1 := actual_suffix_bound R h (84 : Fin 228) 5
  have row84 := split_five (R 84) (hw5 (84 : Fin 228))
  rw [a84,b84,c84,d84] at row84
  have edge84 := h 84 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 2 4)
    ([2,2]++R 84) ([4,4]++R 85) at edge84
  rw [row84] at edge84
  have out85 := high_five (tableFrame 8) 2 2 2 4 5 (coeff (R 84) 4)
    0 2 4 ((R 84).drop 5) (R 85) rfl rfl
    (hw5 (85 : Fin 228)) edge84
  change highPairValue 2 2 0 ((2+(4+(5+((coeff (R 84) 4)+K84)/10)/10)/10)/10)=coeff (R 85) 0 ∧
    highPairValue 2 2 0 ((4+(5+((coeff (R 84) 4)+K84)/10)/10)/10)=coeff (R 85) 1 ∧
    highPairValue 2 4 0 ((5+((coeff (R 84) 4)+K84)/10)/10)=coeff (R 85) 2 ∧
    highPairValue 4 5 0 (((coeff (R 84) 4)+K84)/10)=coeff (R 85) 3 ∧
    highPairValue 5 (coeff (R 84) 4) 0 K84=coeff (R 85) 4 at out85
  obtain ⟨a85,b85,c85,d85,cases85⟩ := original84_scalar
    (coeff (R 84) 4) K84 (coeff (R 85) 0) (coeff (R 85) 1)
    (coeff (R 85) 2) (coeff (R 85) 3) (coeff (R 85) 4) kb84 f84 out85
  have selected : coeff (R 85) 4=14 ∧ (coeff (R 84) 4=18 ∨ K84=0) := by
    rcases cases85 with good | ⟨fifteen85,_,_⟩
    · exact good
    · exact False.elim
        (N76RightPhaseEightySixPrefix88139Fifth1011Cut.right228_phase85_prefix446915_impossible
          R h a85 b85 c85 d85 fifteen85)
  obtain ⟨hw6,one85,a86,b86,c86,d86,f86⟩ :=
    N76RightPhaseEightySixPrefix88139FifthSmallCut.right228_phase85_prefix446914_necessary_shape
      R h a85 b85 c85 d85 selected.1
  have zero84_if_nine : coeff (R 84) 4=9 → K84=0 := by
    intro nine84
    rcases selected.2 with eighteen84 | zero84
    · omega
    · exact zero84
  exact ⟨hw6,zero84_if_nine,a85,b85,c85,d85,selected.1,one85,
    a86,b86,c86,d86,f86⟩

#print axioms right228_phase84_prefix2245_fifth9or18_necessary_carries
end N76RightPhaseEightyFourPrefix2245Fifth918Carries
