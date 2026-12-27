import P196.UniformCapGluing.RightPhaseSeventySixPrefix145To147Carries
import P196.UniformCapGluing.RightPhaseEightyPrefix812ThirdSelection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
For actual original76 prefix[14,6], the actual original77 third
coefficient is at least11, and third76 lies5..9 or at least14.
The earlier pair flow gives Q77=1. Third77=9 or10 would force
actual80[8,12] with third80<=13, contradicting the new third18 selection.
Original77--79 projections retain the actual same-row suffix exits.
Five routine support copies and prior pair proofs receive zero repeated credit.
-/
namespace N76RightPhaseSeventySixPrefix146ThirdSelection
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

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

theorem right228_phase76_prefix146_third_restriction
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=6) :
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    Q 77=1 ∧ 11≤coeff (R 77) 2 ∧
      ((5≤coeff (R 76) 2 ∧ coeff (R 76) 2≤9) ∨
       14≤coeff (R 76) 2) := by
  let C := fun t : Nat => coeff (R t) 2
  let S := fun t : Nat => (R t).drop 3
  let K := fun t : Nat =>
    exitCarry (S t).reverse (tableFrame (t%76)).highIn
  let Q := fun t : Nat =>
    exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
  have qrel (t : Fin 228) : Q t=(C t+K t)/10 := by
    change exitCarry ((R t).drop 2).reverse (tableFrame (t.val%76)).highIn=
      (coeff (R t) 2+
        exitCarry ((R t).drop 3).reverse (tableFrame (t.val%76)).highIn)/10
    rw [split_three (R t) (hw t)]
    exact reverse_exit _ _ _
  have q76eq : Q 76=(C 76+K 76)/10 := qrel (76 : Fin 228)
  have q77eq : Q 77=(C 77+K 77)/10 := qrel (77 : Fin 228)
  have q78eq : Q 78=(C 78+K 78)/10 := qrel (78 : Fin 228)
  have q79eq : Q 79=(C 79+K 79)/10 := qrel (79 : Fin 228)
  have q76b : Q 76≤1 := actual_suffix_bound R h (76 : Fin 228) 2
  have q77b : Q 77≤1 := actual_suffix_bound R h (77 : Fin 228) 2
  have q78b : Q 78≤1 := actual_suffix_bound R h (78 : Fin 228) 2
  have q79b : Q 79≤1 := actual_suffix_bound R h (79 : Fin 228) 2
  have k76b : K 76≤1 := actual_suffix_bound R h (76 : Fin 228) 3
  have k77b : K 77≤1 := actual_suffix_bound R h (77 : Fin 228) 3
  have k78b : K 78≤1 := actual_suffix_bound R h (78 : Fin 228) 3
  have k79b : K 79≤1 := actual_suffix_bound R h (79 : Fin 228) 3
  have prior :=
    N76RightPhaseSeventySixPrefix145To147Carries.right228_phase76_prefix145_to147_carry_refinement
      R h hw 6 (Or.inr (Or.inl rfl)) a76 b76
  rcases prior with ⟨a77,b77,c77value,a78,b78,a79,b79,a80,b80,small,_⟩
  have one77 : Q 77=1 := small (by decide)
  change coeff (R 77) 1=11 at b77
  change C 77=C 76%10+6+Q 76 at c77value
  change coeff (R 78) 1=3+Q 77 at b78
  change coeff (R 79) 1=5+Q 77 at b79
  change coeff (R 80) 1=10+2*Q 77+Q 79 at b80
  have b78four : coeff (R 78) 1=4 := by omega
  have b79six : coeff (R 79) 1=6 := by omega

  have row77 := split_three (R 77) (hw (77 : Fin 228))
  rw [a77,b77] at row77
  change R 77=10::11::C 77::S 77 at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have target78 : 4<([2,2]++R (78 : Nat)).length := by
    have width : 3≤(R (78 : Nat)).length := hw (78 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair78 := actual_low_value (tableFrame 1) [10,10,10] (S 77)
    ([2,2]++R 78) 11 (C 77) 1 1 2 3 rfl rfl target78 edge77
  change lowJointValue 11 (C 77) 1 (K 77)=
    (coeff (R 78) 1,C 78) at pair78
  have third78 := congrArg Prod.snd pair78
  change (C 77+1)%10+(C 77+K 77)%10=C 78 at third78
  clear row77 edge77 pair78

  have row78 := split_three (R 78) (hw (78 : Fin 228))
  rw [a78,b78four] at row78
  change R 78=2::4::C 78::S 78 at row78
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have target79 : 4<([4,4]++R (79 : Nat)).length := by
    have width : 3≤(R (79 : Nat)).length := hw (79 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third79 := actual_high_value (tableFrame 2) [2,2,2] (S 78)
    ([4,4]++R 79) 4 (C 78) 0 2 4 4 rfl rfl target79 edge78
  change C 78%10+(4+(C 78+K 78)/10)%10=C 79 at third79
  rw [←q78eq] at third79
  have rem78 : (4+Q 78)%10=4+Q 78 := Nat.mod_eq_of_lt (by omega)
  rw [rem78] at third79
  clear row78 edge78

  have row79 := split_three (R 79) (hw (79 : Fin 228))
  rw [a79,b79six] at row79
  change R 79=4::6::C 79::S 79 at row79
  have edge79 := h 79 (by decide)
  change Accept (rightFrame (tableFrame 3) 0 4 8)
    ([4,4]++R 79) ([8,8]++R 80) at edge79
  rw [row79] at edge79
  have target80 : 4<([8,8]++R (80 : Nat)).length := by
    have width : 3≤(R (80 : Nat)).length := hw (80 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair80 := actual_low_value (tableFrame 3) [4,4,4] (S 79)
    ([8,8]++R 80) 6 (C 79) 0 4 8 3 rfl rfl target80 edge79
  change lowJointValue 6 (C 79) 0 (K 79)=
    (coeff (R 80) 1,C 80) at pair80
  have third80 := congrArg Prod.snd pair80
  change C 79%10+(C 79+K 79)%10=C 80 at third80
  clear row79 edge79 pair80

  have c77eleven : 11≤C 77 := by
    by_cases hlarge : 11≤C 77
    · exact hlarge
    · have cs : C 77=9 ∨ C 77=10 := by omega
      have nextsmall : C 78≤2 := by
        rcases cs with hc|hc
        · have hk : K 77=1 := by omega
          rw [hc,hk] at third78
          simp only [Nat.reduceAdd,Nat.reduceMod] at third78
          omega
        · have ks : K 77=0 ∨ K 77=1 := by omega
          rcases ks with hk|hk <;> rw [hc,hk] at third78 <;>
            simp only [Nat.reduceAdd,Nat.reduceMod] at third78 <;> omega
      have qzero78 : Q 78=0 := by omega
      have mod78 : C 78%10=C 78 := Nat.mod_eq_of_lt (by omega)
      rw [qzero78,mod78] at third79
      have nextbound : C 79≤6 := by omega
      have qzero79 : Q 79=0 := by omega
      have mod79 : C 79%10=C 79 := Nat.mod_eq_of_lt (by omega)
      have mod79k : (C 79+K 79)%10=C 79+K 79 :=
        Nat.mod_eq_of_lt (by omega)
      rw [mod79,mod79k] at third80
      have c80upper : C 80≤13 := by omega
      have b80twelve : coeff (R 80) 1=12 := by omega
      have selection :=
        N76RightPhaseEightyPrefix812ThirdSelection.right228_phase80_prefix812_third_eighteen
          R h hw a80 b80twelve
      have c80eighteen : C 80=18 := selection.1
      omega
  have c76range : (5≤C 76 ∧ C 76≤9) ∨ 14≤C 76 := by
    by_cases hlarge : 14≤C 76
    · exact Or.inr hlarge
    · by_cases hsmall : C 76≤9
      · have hlo : 5≤C 76 := by
          by_cases hl : 5≤C 76
          · exact hl
          · have zero76 : Q 76=0 := by omega
            have cmod76 : C 76%10=C 76 := Nat.mod_eq_of_lt (by omega)
            rw [cmod76,zero76] at c77value
            omega
        exact Or.inl ⟨hlo,hsmall⟩
      · have cs : C 76=10 ∨ C 76=11 ∨ C 76=12 ∨ C 76=13 := by omega
        have qone76 : Q 76=1 := by omega
        rcases cs with hc|hc|hc|hc <;> rw [hc,qone76] at c77value <;>
          simp only [Nat.reduceMod,Nat.reduceAdd] at c77value <;> omega
  exact ⟨one77,c77eleven,c76range⟩

#print axioms right228_phase76_prefix146_third_restriction
end N76RightPhaseSeventySixPrefix146ThirdSelection
