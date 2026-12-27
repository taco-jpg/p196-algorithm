import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A physical original54--56 seventh-column obstruction. With the displayed
six actual prefix cells and independent widths>=7, actual drop6 exits
at55 and57 cannot both equal1. The source and target exits are those of
the same original suffixes. Four copied projection/bound supports and
three elementary width/suffix supports receive zero repeated credit.
-/
namespace N76RightPhaseFiftyFourSixthZeroSeventhCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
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

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_seven (V : List Nat) (hv : 7≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::
      coeff V 5::coeff V 6::V.drop 7 := by
  match V with
  | a::b::c::d::e::f::g::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv
  | [_,_,_,_,_] => simp at hv
  | [_,_,_,_,_,_] => simp at hv

private theorem seventh_exit (V : List Nat) (hv : 7≤V.length) (hi : Nat) :
    exitCarry (V.drop 6).reverse hi=
      (coeff V 6+exitCarry (V.drop 7).reverse hi)/10 := by
  have suffix : V.drop 6=coeff V 6::V.drop 7 := by
    rw [split_seven V hv]
    rfl
  rw [suffix,reverse_exit]

private theorem padded_seven_bound
    (u : Nat) (V : List Nat) (hv : 7≤V.length) :
    8<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem seventh_strip_impossible
    (y55 i55 y56 i56 y57 i57 : Nat)
    (i55b : i55≤1) (i56b : i56≤1) (i57b : i57≤1)
    (upper55 : y55≤10) (one55 : (y55+i55)/10=1)
    (step55 : y56=y55%10+(y55+i55)%10)
    (step56 : y57=(y56+1)%10+2+(y56+i56)/10)
    (one57 : (y57+i57)/10=1) : False := by
  have cases55 : y55=9 ∨ y55=10 := by omega
  have casesI55 : i55=0 ∨ i55=1 := by omega
  have casesI56 : i56=0 ∨ i56=1 := by omega
  rcases cases55 with rfl | rfl <;>
    rcases casesI55 with rfl | rfl <;>
    rcases casesI56 with rfl | rfl <;>
    simp_all only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  all_goals omega

theorem right228_phase54_56_sixth0512_double_one_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw7 : ∀ p : Fin 228,7≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=13) (d54 : coeff (R 54) 3=9)
    (f54 : coeff (R 54) 4=5) (x54 : coeff (R 54) 5=0)
    (a55 : coeff (R 55) 0=4) (b55 : coeff (R 55) 1=8)
    (c55 : coeff (R 55) 2=10) (d55 : coeff (R 55) 3=3)
    (f55 : coeff (R 55) 4=15) (x55 : coeff (R 55) 5=5)
    (a56 : coeff (R 56) 0=8) (b56 : coeff (R 56) 1=17)
    (c56 : coeff (R 56) 2=0) (d56 : coeff (R 56) 3=8)
    (f56 : coeff (R 56) 4=10) (x56 : coeff (R 56) 5=12)
    (one55 : exitCarry ((R 55).drop 6).reverse (tableFrame 55).highIn=1)
    (one57 : exitCarry ((R 57).drop 6).reverse (tableFrame 57).highIn=1) : False := by
  let Y := fun t : Nat => coeff (R t) 6
  let W := fun t : Nat => (R t).drop 7
  let H := fun t : Nat => exitCarry ((R t).drop 6).reverse (tableFrame t).highIn
  let I := fun t : Nat => exitCarry (W t).reverse (tableFrame t).highIn
  change H 55=1 at one55
  change H 57=1 at one57
  have h54b : H 54≤1 := actual_suffix_bound R h (54 : Fin 228) 6
  have h56b : H 56≤1 := actual_suffix_bound R h (56 : Fin 228) 6
  have i55b : I 55≤1 := actual_suffix_bound R h (55 : Fin 228) 7
  have i56b : I 56≤1 := actual_suffix_bound R h (56 : Fin 228) 7
  have i57b : I 57≤1 := actual_suffix_bound R h (57 : Fin 228) 7
  have relH54 : H 54=(Y 54+I 54)/10 := seventh_exit (R 54) (hw7 54) _
  have relH55 : H 55=(Y 55+I 55)/10 := seventh_exit (R 55) (hw7 55) _
  have relH56 : H 56=(Y 56+I 56)/10 := seventh_exit (R 56) (hw7 56) _
  have relH57 : H 57=(Y 57+I 57)/10 := seventh_exit (R 57) (hw7 57) _

  have row54 := split_seven (R 54) (hw7 54)
  rw [a54,b54,c54,d54,f54,x54] at row54
  change R 54=2::6::13::9::5::0::Y 54::W 54 at row54
  have edge54 := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge54
  rw [row54] at edge54
  have seventh55 := actual_high_value (tableFrame 54) [2,2,2,6,13,9,5] (W 54)
    ([4,4]++R 55) 0 (Y 54) 0 2 4 8 rfl rfl
    (padded_seven_bound 4 (R 55) (hw7 55)) edge54
  change Y 54%10+(0+(Y 54+I 54)/10)%10=Y 55 at seventh55
  rw [←relH54] at seventh55
  simp only [Nat.zero_add] at seventh55
  have upper55 : Y 55≤10 := by omega
  clear row54 edge54 seventh55

  have row55 := split_seven (R 55) (hw7 55)
  rw [a55,b55,c55,d55,f55,x55] at row55
  change R 55=4::8::10::3::15::5::Y 55::W 55 at row55
  have edge55 := h 55 (by decide)
  change Accept (rightFrame (tableFrame 55) 0 4 8)
    ([4,4]++R 55) ([8,8]++R 56) at edge55
  rw [row55] at edge55
  have seventh56 := congrArg Prod.snd
    (actual_low_value (tableFrame 55) [4,4,4,8,10,3,15] (W 55)
      ([8,8]++R 56) 5 (Y 55) 0 4 8 7 rfl rfl
      (padded_seven_bound 8 (R 56) (hw7 56)) edge55)
  change Y 55%10+(Y 55+I 55)%10=Y 56 at seventh56
  have step55 : Y 56=Y 55%10+(Y 55+I 55)%10 := seventh56.symm
  clear row55 edge55 seventh56

  have row56 := split_seven (R 56) (hw7 56)
  rw [a56,b56,c56,d56,f56,x56] at row56
  change R 56=8::17::0::8::10::12::Y 56::W 56 at row56
  have edge56 := h 56 (by decide)
  change Accept (rightFrame (tableFrame 56) 0 8 16)
    ([8,8]++R 56) ([16,16]++R 57) at edge56
  rw [row56] at edge56
  have seventh57 := actual_high_value (tableFrame 56) [8,8,8,17,0,8,10] (W 56)
    ([16,16]++R 57) 12 (Y 56) 0 8 16 8 rfl rfl
    (padded_seven_bound 16 (R 57) (hw7 57)) edge56
  change (Y 56+1)%10+(12+(Y 56+I 56)/10)%10=Y 57 at seventh57
  have rem56 : (12+(Y 56+I 56)/10)%10=2+(Y 56+I 56)/10 := by
    rw [←relH56]
    omega
  rw [rem56] at seventh57
  have step56 : Y 57=(Y 56+1)%10+2+(Y 56+I 56)/10 := by
    simpa only [Nat.add_assoc] using seventh57.symm
  have one55scalar : (Y 55+I 55)/10=1 := relH55.symm.trans one55
  have one57scalar : (Y 57+I 57)/10=1 := relH57.symm.trans one57
  exact seventh_strip_impossible (Y 55) (I 55) (Y 56) (I 56) (Y 57) (I 57)
    i55b i56b i57b upper55 one55scalar step55 step56 one57scalar

end N76RightPhaseFiftyFourSixthZeroSeventhCut

#print axioms N76RightPhaseFiftyFourSixthZeroSeventhCut.right228_phase54_56_sixth0512_double_one_impossible
