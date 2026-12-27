import P196.UniformCapGluing.RightPhaseSeventySixPrefix147One77

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
For original actual76 prefix[14,7,C76] with13<=C76<=16, retain the
actual77/78 coefficient equations and the existing Q77=Q79=1 conclusion.
The upper endpoint C76=16 forces the actual drop3 exit K77=0.
At C76=13, K77=0 forces the actual drop3 exit K79=1.
All carries belong to the original rows; no suffix choices are independent.
Five exact routine supports and the retained physical77/78 flow receive
zero repeated mathematical credit.
-/
namespace N76RightPhaseSeventySixPrefix147UpperThirdCarries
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

theorem right228_phase76_prefix147_upper_third_carry_refinement
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76lo : 13≤coeff (R 76) 2) (c76hi : coeff (R 76) 2≤16) :
    let C := fun t : Nat => coeff (R t) 2
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    Q 76=1 ∧ Q 77=1 ∧ Q 79=1 ∧
      C 77+2=C 76 ∧ C 78+23=2*C 76+K 77 ∧
      C 79=C 78%10+6+Q 78 ∧
      (C 76=13 → K 77=0 → K 79=1 ∧ C 78=3 ∧ C 79=9) ∧
      (C 76=16 → K 77=0 ∧ C 78=9 ∧ Q 78=K 78 ∧ C 79=15+K 78) := by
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
      R h hw 7 (Or.inr (Or.inr rfl)) a76 b76
  rcases prior with ⟨a77,b77,c77value,a78,b78,_,_,_,_,_,parity⟩
  change coeff (R 77) 1=12 at b77
  change C 77=C 76%10+7+Q 76 at c77value
  change coeff (R 78) 1=5+Q 77 at b78
  have qsame : Q 77=Q 79 := parity rfl
  have c77lower : 7≤C 77 := by omega

  have row77 := split_three (R 77) (hw (77 : Fin 228))
  rw [a77,b77] at row77
  change R 77=10::12::C 77::S 77 at row77
  have edge77 := h 77 (by decide)
  change Accept (rightFrame (tableFrame 1) 1 1 2)
    ([10,10]++R 77) ([2,2]++R 78) at edge77
  rw [row77] at edge77
  have target78 : 4<([2,2]++R 78).length := by
    have width : 3≤(R (78 : Nat)).length := hw (78 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair78 := actual_low_value (tableFrame 1) [10,10,10] (S 77)
    ([2,2]++R 78) 12 (C 77) 1 1 2 3 rfl rfl target78 edge77
  change lowJointValue 12 (C 77) 1 (K 77)=
    (coeff (R 78) 1,C 78) at pair78
  have third78 := congrArg Prod.snd pair78
  change (C 77+1)%10+(C 77+K 77)%10=C 78 at third78
  clear row77 edge77 pair78

  have row78 := split_three (R 78) (hw (78 : Fin 228))
  rw [a78,b78] at row78
  change R 78=2::(5+Q 77)::C 78::S 78 at row78
  have edge78 := h 78 (by decide)
  change Accept (rightFrame (tableFrame 2) 0 2 4)
    ([2,2]++R 78) ([4,4]++R 79) at edge78
  rw [row78] at edge78
  have target79 : 4<([4,4]++R 79).length := by
    have width : 3≤(R (79 : Nat)).length := hw (79 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have third79 := actual_high_value (tableFrame 2) [2,2,2] (S 78)
    ([4,4]++R 79) (5+Q 77) (C 78) 0 2 4 4 rfl rfl target79 edge78
  change (C 78+(5+Q 77)/10)%10+
    (5+Q 77+(C 78+K 78)/10)%10=C 79 at third79
  rw [←q78eq] at third79
  have prefix78 : (5+Q 77)/10=0 := by omega
  have rem78 : (5+Q 77+Q 78)%10=5+Q 77+Q 78 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [prefix78,Nat.add_zero,rem78] at third79
  clear row78 edge78

  change 13≤C 76 at c76lo
  change C 76≤16 at c76hi
  have established :=
    N76RightPhaseSeventySixPrefix147One77.right228_phase76_prefix147_one77_third_restriction
      R h hw a76 b76
  change Q 77=1 ∧ Q 79=1 ∧ 11≤C 77 ∧
    ((4≤C 76 ∧ C 76≤9) ∨ 13≤C 76) at established
  have one77 : Q 77=1 := established.1
  have one79 : Q 79=1 := established.2.1
  have one76 : Q 76=1 := by omega
  have c76div : C 76/10=1 := by omega
  have c76balance := Nat.mod_add_div (C 76) 10
  rw [c76div] at c76balance
  simp only [Nat.mul_one] at c76balance
  rw [one76] at c77value
  have third77linear : C 77+2=C 76 := by omega
  have c77lo : 11≤C 77 := by omega
  have c77hi : C 77≤14 := by omega
  have c77div1 : (C 77+1)/10=1 := by omega
  have c77divk : (C 77+K 77)/10=1 := by omega
  have c77balance1 := Nat.mod_add_div (C 77+1) 10
  have c77balancek := Nat.mod_add_div (C 77+K 77) 10
  rw [c77div1] at c77balance1
  rw [c77divk] at c77balancek
  simp only [Nat.mul_one] at c77balance1 c77balancek
  have third78linear : C 78+23=2*C 76+K 77 := by omega
  rw [one77] at third79
  have third79linear : C 79=C 78%10+6+Q 78 := by
    simpa only [Nat.reduceAdd,Nat.add_assoc] using third79.symm
  have thirteen : C 76=13 → K 77=0 → K 79=1 ∧ C 78=3 ∧ C 79=9 := by
    intro hc hk
    have hc78 : C 78=3 := by omega
    have hq78 : Q 78=0 := by omega
    have hc79 : C 79=9 := by
      rw [hc78,hq78] at third79linear
      simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.add_zero] using third79linear
    have hk79 : K 79=1 := by omega
    exact ⟨hk79,hc78,hc79⟩
  have sixteen :
      C 76=16 → K 77=0 ∧ C 78=9 ∧ Q 78=K 78 ∧ C 79=15+K 78 := by
    intro hc
    have hk77 : K 77=0 := by
      by_cases hz : K 77=0
      · exact hz
      · have ho : K 77=1 := by omega
        have hc78 : C 78=10 := by omega
        have hq78 : Q 78=1 := by omega
        have hc79 : C 79=7 := by
          rw [hc78,hq78] at third79linear
          simpa only [Nat.reduceMod,Nat.reduceAdd] using third79linear
        have hq79 : Q 79=0 := by omega
        omega
    have hc78 : C 78=9 := by omega
    have hq78 : Q 78=K 78 := by omega
    have hc79 : C 79=15+K 78 := by
      rw [hc78,hq78] at third79linear
      simpa only [Nat.reduceMod,Nat.reduceAdd] using third79linear
    exact ⟨hk77,hc78,hq78,hc79⟩
  exact ⟨one76,one77,one79,third77linear,third78linear,third79linear,thirteen,sixteen⟩

#print axioms right228_phase76_prefix147_upper_third_carry_refinement
end N76RightPhaseSeventySixPrefix147UpperThirdCarries
