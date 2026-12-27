import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The original65 and66 fifth-column projections exclude the actual prefixes
65[10,12,12,9] and66[2,6,5,9] when the original drop4 exits65,66,67 all vanish.
Independent widths>=5 suffice; no fixed cap length or free carries are used.
Six copied projection supports receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSixtyFiveFourthNineZeroExits
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection N76RightLowPairProjection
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

private theorem zero_carry_low_nine_positive (a g : Nat)
    (hz : (a+g)/10=0) :
    0<(a+1)%10+(a+g)%10 := by
  have sumsmall : a+g<10 := by omega
  have rem : (a+g)%10=a+g := Nat.mod_eq_of_lt sumsmall
  rw [rem]
  by_cases nine : a=9
  · have gzero : g=0 := by omega
    simpa only [nine,gzero,Nat.reduceAdd,Nat.reduceMod] using (by decide : 0<9)
  · have small : a≤8 := by omega
    have remnext : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    rw [remnext]
    omega

theorem right228_phase65_66_fourth_nine_zero_exits_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a65 : coeff (R 65) 0=10) (b65 : coeff (R 65) 1=12)
    (c65 : coeff (R 65) 2=12) (d65 : coeff (R 65) 3=9)
    (a66 : coeff (R 66) 0=2) (b66 : coeff (R 66) 1=6)
    (c66 : coeff (R 66) 2=5) (d66 : coeff (R 66) 3=9)
    (zero65 : exitCarry ((R 65).drop 4).reverse (tableFrame 65).highIn=0)
    (zero66 : exitCarry ((R 66).drop 4).reverse (tableFrame 66).highIn=0)
    (zero67 : exitCarry ((R 67).drop 4).reverse (tableFrame 67).highIn=0) : False := by
  let F := fun t : Nat => coeff (R t) 4
  let S := fun t : Nat => (R t).drop 5
  let G := fun t : Nat => exitCarry (S t).reverse (tableFrame t).highIn
  have rel65 : exitCarry ((R 65).drop 4).reverse (tableFrame 65).highIn=
      (F 65+G 65)/10 := fifth_exit (R 65) (hw (65 : Fin 228)) _
  have rel66 : exitCarry ((R 66).drop 4).reverse (tableFrame 66).highIn=
      (F 66+G 66)/10 := fifth_exit (R 66) (hw (66 : Fin 228)) _
  have rel67 : exitCarry ((R 67).drop 4).reverse (tableFrame 67).highIn=
      (F 67+G 67)/10 := fifth_exit (R 67) (hw (67 : Fin 228)) _
  have q65zero : (F 65+G 65)/10=0 := rel65.symm.trans zero65
  have q66zero : (F 66+G 66)/10=0 := rel66.symm.trans zero66
  have q67zero : (F 67+G 67)/10=0 := rel67.symm.trans zero67
  have f66bound : F 66≤9 := by omega
  have f67bound : F 67≤9 := by omega

  have row65 := split_five (R 65) (hw (65 : Fin 228))
  rw [a65,b65,c65,d65] at row65
  change R 65=10::12::12::9::F 65::S 65 at row65
  have edge65 := h 65 (by decide)
  change Accept (rightFrame (tableFrame 65) 1 1 2)
    ([10,10]++R 65) ([2,2]++R 66) at edge65
  rw [row65] at edge65
  have fifth66 := congrArg Prod.snd
    (actual_low_value (tableFrame 65) [10,10,10,12,12] (S 65)
      ([2,2]++R 66) 9 (F 65) 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 66) (hw (66 : Fin 228))) edge65)
  change (F 65+1)%10+(F 65+G 65)%10=F 66 at fifth66
  have f66positive : 0<F 66 := by
    rw [←fifth66]
    exact zero_carry_low_nine_positive (F 65) (G 65) q65zero
  clear row65 edge65 fifth66

  have row66 := split_five (R 66) (hw (66 : Fin 228))
  rw [a66,b66,c66,d66] at row66
  change R 66=2::6::5::9::F 66::S 66 at row66
  have edge66 := h 66 (by decide)
  change Accept (rightFrame (tableFrame 66) 0 2 4)
    ([2,2]++R 66) ([4,4]++R 67) at edge66
  rw [row66] at edge66
  have fifth67 := actual_high_value (tableFrame 66) [2,2,2,6,5] (S 66)
    ([4,4]++R 67) 9 (F 66) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 67) (hw (67 : Fin 228))) edge66
  change F 66%10+(9+(F 66+G 66)/10)%10=F 67 at fifth67
  have rem66 : F 66%10=F 66 := Nat.mod_eq_of_lt (by omega)
  rw [rem66,q66zero] at fifth67
  simp only [Nat.add_zero,Nat.reduceMod] at fifth67
  omega

end N76RightPhaseSixtyFiveFourthNineZeroExits

#print axioms N76RightPhaseSixtyFiveFourthNineZeroExits.right228_phase65_66_fourth_nine_zero_exits_impossible
