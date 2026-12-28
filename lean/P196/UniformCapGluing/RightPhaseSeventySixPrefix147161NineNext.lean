import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161FifthStrip
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147UpperThirdCarries
import P196.UniformCapGluing.RightPhaseSeventyEightPrefix269189SixthDescent

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Connect the actual76 [14,7,16,1] fifth77=9 branch to the original78
sixth descent. Width five and both required drop-five exits are derived
from existing actual carry conclusions; no new width or suffix premise
is inserted. All coefficients and exits refer to the same original R.
Seven exact routine supports receive zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventySixPrefix147161NineNext
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection
open N76RightLowJointProjection N76RightLowPairProjection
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

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

theorem right228_phase76_prefix147161_fifth77_nine_sixth_descent
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76 : coeff (R 76) 2=16) (d76 : coeff (R 76) 3=1)
    (f77 : coeff (R 77) 4=9) :
    (∀ p : Fin 228,6≤(R p).length) ∧
    coeff (R 78) 4=9 ∧ coeff (R 79) 4=9 ∧
    exitCarry ((R 77).drop 5).reverse (tableFrame 1).highIn=1 ∧
    exitCarry ((R 78).drop 5).reverse (tableFrame 2).highIn=1 ∧
    exitCarry ((R 79).drop 5).reverse (tableFrame 3).highIn=1 ∧
    coeff (R 78) 5=18 ∧ coeff (R 79) 5=9 ∧
    exitCarry ((R 79).drop 6).reverse (tableFrame 3).highIn=1 := by
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have strip :=
    N76RightPhaseSeventySixPrefix147161FifthStrip.right228_phase76_prefix147161_fifth_strip
      R h hw a76 b76 c76 d76
  have hw5 : ∀ p : Fin 228,5≤(R p).length := strip.1
  have late :=
    N76RightPhaseSeventySixPrefix147161LateCarries.right228_phase76_prefix147161_late_carries
      R h hw a76 b76 c76 d76
  have e77 : E 77=1 := late.1
  have e79 : E 79=1 := late.2.1
  have d77 : coeff (R 77) 3=8 := late.2.2.1
  have d78 : coeff (R 78) 3=18 := late.2.2.2.1
  have lo76 : 13≤coeff (R 76) 2 := by omega
  have hi76 : coeff (R 76) 2≤16 := by omega
  have upper :=
    N76RightPhaseSeventySixPrefix147UpperThirdCarries.right228_phase76_prefix147_upper_third_carry_refinement
      R h hw3 a76 b76 lo76 hi76
  rcases upper with ⟨_,q77,_,c77balance,_,_,_,sixteen⟩
  change coeff (R 77) 2+2=coeff (R 76) 2 at c77balance
  have c77 : coeff (R 77) 2=14 := by omega
  have c78 : coeff (R 78) 2=9 := (sixteen c76).2.1
  have prior :=
    N76RightPhaseSeventySixPrefix145To147Carries.right228_phase76_prefix145_to147_carry_refinement
      R h hw3 7 (Or.inr (Or.inr rfl)) a76 b76
  rcases prior with ⟨a77,b77,_,a78,b78,_,_,_,_,_,_⟩
  change coeff (R 77) 1=12 at b77
  change coeff (R 78) 1=
    5+exitCarry ((R 77).drop 2).reverse (tableFrame 1).highIn at b78
  change exitCarry ((R 77).drop 2).reverse (tableFrame 1).highIn=1 at q77
  have b78six : coeff (R 78) 1=6 := by omega
  have g77b : G 77≤1 := actual_suffix_bound R h (77 : Fin 228) 5
  have g78b : G 78≤1 := actual_suffix_bound R h (78 : Fin 228) 5
  have g79b : G 79≤1 := actual_suffix_bound R h (79 : Fin 228) 5
  have rel77 : E 77=(F 77+G 77)/10 :=
    fifth_exit (R 77) (hw5 (77 : Fin 228)) (tableFrame 1).highIn
  have f77value : F 77=9 := f77
  have g77one : G 77=1 := by omega

  have row77 := split_five (R 77) (hw5 (77 : Fin 228))
  rw [a77,b77,c77,d77,f77] at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have fifth78 := congrArg Prod.snd
    (actual_low_value (tableFrame 1) [10,10,10,12,14]
      ((R 77).drop 5) ([2,2]++R 78) 8 9 1 1 2 5 rfl rfl
      (padded_five_bound 2 (R 78) (hw5 (78 : Fin 228))) edge77)
  change lowPairValue 8 9 1 (G 77)=F 78 at fifth78
  rw [g77one] at fifth78
  have f78value : F 78=9 := by
    simpa only [lowPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using fifth78.symm
  have f78 : coeff (R 78) 4=9 := f78value

  have row78 := split_five (R 78) (hw5 (78 : Fin 228))
  rw [a78,b78six,c78,d78,f78] at row78
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have fifth79 := actual_high_value (tableFrame 2) [2,2,2,6,9]
    ((R 78).drop 5) ([4,4]++R 79) 18 9 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 79) (hw5 (79 : Fin 228))) edge78
  change highPairValue 18 9 0 (G 78)=F 79 at fifth79
  have f79eq : F 79=8+G 78 := by
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at fifth79
    omega
  have rel79 : E 79=(F 79+G 79)/10 :=
    fifth_exit (R 79) (hw5 (79 : Fin 228)) (tableFrame 3).highIn
  have g78one : G 78=1 := by omega
  have g79one : G 79=1 := by omega
  have f79 : coeff (R 79) 4=9 := by change F 79=9; omega
  have descent :=
    N76RightPhaseSeventyEightPrefix269189SixthDescent.right228_phase78_prefix269189_double_one_sixth
      R h a78 b78six c78 d78 f78 g78one g79one
  exact ⟨descent.1,f78,f79,g77one,g78one,g79one,
    descent.2.1,descent.2.2.1,descent.2.2.2⟩

#print axioms right228_phase76_prefix147161_fifth77_nine_sixth_descent
end N76RightPhaseSeventySixPrefix147161NineNext
