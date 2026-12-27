import P196.UniformCapGluing.RightPhaseSeventySixPrefix145To147Carries

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
For actual original76 prefix[14,7], the already proved equality Q77=Q79
combines with the actual77/78 third coefficients to force both exits1.
This gives C77>=11 and excludes C76 in0..3 and10..12.
The proof retains original rows, independent widths, and same-row exits.
Five routine supports and the earlier pair flow receive zero repeated credit.
-/
namespace N76RightPhaseSeventySixPrefix147One77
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

theorem right228_phase76_prefix147_one77_third_restriction
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228,3≤(R t).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7) :
    let Q := fun t : Nat =>
      exitCarry ((R t).drop 2).reverse (tableFrame (t%76)).highIn
    Q 77=1 ∧ Q 79=1 ∧ 11≤coeff (R 77) 2 ∧
      ((4≤coeff (R 76) 2 ∧ coeff (R 76) 2≤9) ∨
       13≤coeff (R 76) 2) := by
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

  have one77 : Q 77=1 := by
    by_cases ho : Q 77=1
    · exact ho
    · have zero77 : Q 77=0 := by omega
      have cs : C 77=7 ∨ C 77=8 ∨ C 77=9 := by omega
      have nexts : C 78=9 ∨ C 78=15 ∨ C 78=16 ∨ C 78=17 ∨ C 78=18 := by
        rcases cs with hc|hc|hc
        · have ks : K 77=0 ∨ K 77=1 := by omega
          rcases ks with hk|hk <;> rw [hc,hk] at third78 <;>
            simp only [Nat.reduceAdd,Nat.reduceMod] at third78 <;> omega
        · have ks : K 77=0 ∨ K 77=1 := by omega
          rcases ks with hk|hk <;> rw [hc,hk] at third78 <;>
            simp only [Nat.reduceAdd,Nat.reduceMod] at third78 <;> omega
        · have hk : K 77=0 := by omega
          rw [hc,hk] at third78
          simp only [Nat.reduceAdd,Nat.reduceMod] at third78
          omega
      have c79lower : 11≤C 79 := by
        rcases nexts with hc|hc|hc|hc|hc
        · rw [hc,zero77] at third79
          simp only [Nat.reduceMod,Nat.reduceAdd] at third79
          omega
        · have hq : Q 78=1 := by omega
          rw [hc,zero77,hq] at third79
          simp only [Nat.reduceMod,Nat.reduceAdd] at third79
          omega
        · have hq : Q 78=1 := by omega
          rw [hc,zero77,hq] at third79
          simp only [Nat.reduceMod,Nat.reduceAdd] at third79
          omega
        · have hq : Q 78=1 := by omega
          rw [hc,zero77,hq] at third79
          simp only [Nat.reduceMod,Nat.reduceAdd] at third79
          omega
        · have hq : Q 78=1 := by omega
          rw [hc,zero77,hq] at third79
          simp only [Nat.reduceMod,Nat.reduceAdd] at third79
          omega
      have one79 : Q 79=1 := by omega
      omega
  have one79 : Q 79=1 := by omega
  have c77eleven : 11≤C 77 := by
    by_cases hlarge : 11≤C 77
    · exact hlarge
    · have cs : C 77=9 ∨ C 77=10 := by omega
      rcases cs with hc|hc
      · have hk : K 77=1 := by omega
        rw [hc,hk] at third78
        simp only [Nat.reduceAdd,Nat.reduceMod] at third78
        have zero78 : C 78=0 := by omega
        have qzero78 : Q 78=0 := by omega
        rw [zero78,one77,qzero78] at third79
        simp only [Nat.reduceMod,Nat.reduceAdd] at third79
        omega
      · have nextsmall : C 78≤2 := by
          have ks : K 77=0 ∨ K 77=1 := by omega
          rcases ks with hk|hk <;> rw [hc,hk] at third78 <;>
            simp only [Nat.reduceAdd,Nat.reduceMod] at third78 <;> omega
        have qzero78 : Q 78=0 := by omega
        have cmod78 : C 78%10=C 78 := Nat.mod_eq_of_lt (by omega)
        rw [cmod78,one77,qzero78] at third79
        simp only [Nat.add_zero,Nat.reduceAdd] at third79
        omega
  have c76range : (4≤C 76 ∧ C 76≤9) ∨ 13≤C 76 := by
    by_cases hlarge : 13≤C 76
    · exact Or.inr hlarge
    · by_cases hsmall : C 76≤9
      · have hlo : 4≤C 76 := by
          by_cases hl : 4≤C 76
          · exact hl
          · have zero76 : Q 76=0 := by omega
            have cmod76 : C 76%10=C 76 := Nat.mod_eq_of_lt (by omega)
            rw [cmod76,zero76] at c77value
            omega
        exact Or.inl ⟨hlo,hsmall⟩
      · have cs : C 76=10 ∨ C 76=11 ∨ C 76=12 := by omega
        have qone76 : Q 76=1 := by omega
        rcases cs with hc|hc|hc <;> rw [hc,qone76] at c77value <;>
          simp only [Nat.reduceMod,Nat.reduceAdd] at c77value <;> omega
  exact ⟨one77,one79,c77eleven,c76range⟩

#print axioms right228_phase76_prefix147_one77_third_restriction
end N76RightPhaseSeventySixPrefix147One77
