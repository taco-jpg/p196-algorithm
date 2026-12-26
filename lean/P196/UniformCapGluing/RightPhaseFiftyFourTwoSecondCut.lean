import P196.UniformCapGluing.RightPhaseFiftyFourHeadSelection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
An original phase54 head2 permits only eleven second coefficients.
Eight excluded choices force a phase59 or phase60 head contradicting
the existing original head selections. The earlier informal claim
that only second3 or12 survived was withdrawn; those two are excluded.
An actual phase53[10,10,C] with C<=14 is restricted to five carry-coupled
third-coefficient cases. Nine exact private supports receive zero
repeated mathematical credit.
The physical adapter retains Right228 rotation0 and independent widths.
-/
namespace N76RightPhaseFiftyFourTwoSecondCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightLowJointProjection
open N76RightPhaseFiftyFourHeadSelection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem high_arithmetic (u a b y z : Nat)
    (h : LocalEdge true false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(u+(a+(b+k)/10)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(a+(b+k)/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  change some ((a+u/10)%10+(u+(a+(b+k)/10)/10)%10,
    (b+(a+u/10)/10)%10+(a+(b+k)/10)%10)=some (y,z) at hs
  have hp := Option.some.inj hs
  exact ⟨k,hk,(congrArg Prod.fst hp).symm,(congrArg Prod.snd hp).symm⟩

private theorem low_arithmetic_with_collar (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 ∧
      (u+(a+(b+k)/10)/10)%10=(u+u/10)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm,hc⟩
  · simp [localStep,hc] at hs

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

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

private theorem phase55_four_high_second_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a55 : (A (55 : Fin 228) : Nat)=4)
    (b55 : 10≤(B (55 : Fin 228) : Nat)) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have a59 := (prefix_orbit_phase54_head_selection A B h).2.2.1
  have e55 := h (55 : Fin 228)
  change LocalEdge false false 4 (A 55) (B 55) (A 56) (B 56) at e55
  obtain ⟨k55,hk55,first55,_second55,_collar55⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e55
  clear e55 _second55 _collar55
  have q55 : ((B (55 : Fin 228) : Nat)+k55)/10=1 := by
    have bb := boundB 55
    omega
  have a56 : (A (56 : Fin 228) : Nat)=9 := by
    simpa only [a55,q55,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first55
  clear first55

  have e56 := h (56 : Fin 228)
  change LocalEdge true false 8 (A 56) (B 56) (A 57) (B 57) at e56
  obtain ⟨k56,hk56,first56,_second56⟩ := high_arithmetic 8 _ _ _ _ e56
  clear e56 _second56
  have q56 : ((B (56 : Fin 228) : Nat)+k56)/10≤1 := by
    have bb := boundB 56
    omega
  have a57range : 17≤(A (57 : Fin 228) : Nat) ∧ (A 57 : Nat)≤18 := by
    simp only [a56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] at first56
    have choices : ((B (56 : Fin 228) : Nat)+k56)/10=0 ∨
        ((B (56 : Fin 228) : Nat)+k56)/10=1 := by omega
    rcases choices with q | q <;>
      simp only [q,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first56 <;>
      constructor <;> omega
  clear first56

  have e57 := h (57 : Fin 228)
  change LocalEdge false false 16 (A 57) (B 57) (A 58) (B 58) at e57
  obtain ⟨k57,hk57,first57,_second57,_collar57⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e57
  clear e57 _second57 _collar57
  have q57 : ((B (57 : Fin 228) : Nat)+k57)/10≤1 := by
    have bb := boundB 57
    omega
  have a58range : 15≤(A (58 : Fin 228) : Nat) ∧ (A 58 : Nat)≤18 := by
    simp only [Nat.reduceDiv] at first57
    constructor <;> omega
  clear first57

  have e58 := h (58 : Fin 228)
  change LocalEdge true false 14 (A 58) (B 58) (A 59) (B 59) at e58
  obtain ⟨k58,hk58,first58,_second58⟩ := high_arithmetic 14 _ _ _ _ e58
  clear e58 _second58
  have q58 : ((B (58 : Fin 228) : Nat)+k58)/10≤1 := by
    have bb := boundB 58
    omega
  have outer58 : ((A (58 : Fin 228) : Nat)+
      ((B (58 : Fin 228) : Nat)+k58)/10)/10=1 := by omega
  simp only [a59,outer58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first58
  omega

private theorem phase55_four_second_three_five_impossible
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a55 : (A (55 : Fin 228) : Nat)=4)
    (b55 : (B (55 : Fin 228) : Nat)=3 ∨ (B 55 : Nat)=5) : False := by
  have boundB (t : Fin 228) : (B t : Nat)≤18 :=
    Nat.le_of_lt_succ (B t).isLt
  have selected := prefix_orbit_phase54_head_selection A B h
  have a59 : (A (59 : Fin 228) : Nat)=10 := selected.2.2.1
  have a60 : (A (60 : Fin 228) : Nat)=2 := selected.2.2.2
  clear selected
  have e55 := h (55 : Fin 228)
  change LocalEdge false false 4 (A 55) (B 55) (A 56) (B 56) at e55
  obtain ⟨k55,hk55,first55,second55,_collar55⟩ :=
    low_arithmetic_with_collar 4 _ _ _ _ e55
  clear e55 _collar55
  have q55 : ((B (55 : Fin 228) : Nat)+k55)/10=0 := by
    rcases b55 with b | b <;> omega
  have a56 : (A (56 : Fin 228) : Nat)=8 := by
    simpa only [a55,q55,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first55
  have b56range :
      (6≤(B (56 : Fin 228) : Nat) ∧ (B 56 : Nat)≤7) ∨
      (10≤(B (56 : Fin 228) : Nat) ∧ (B 56 : Nat)≤11) := by
    rcases b55 with three | five
    · apply Or.inl
      simp only [a55,three,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second55
      constructor <;> omega
    · apply Or.inr
      simp only [a55,five,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second55
      constructor <;> omega
  clear first55 second55

  have e56 := h (56 : Fin 228)
  change LocalEdge true false 8 (A 56) (B 56) (A 57) (B 57) at e56
  obtain ⟨k56,hk56,first56,second56⟩ := high_arithmetic 8 _ _ _ _ e56
  clear e56
  have q56bound : ((B (56 : Fin 228) : Nat)+k56)/10≤1 := by
    have bb := boundB 56
    omega
  have outer56 : (8+((B (56 : Fin 228) : Nat)+k56)/10)/10=0 := by omega
  have a57 : (A (57 : Fin 228) : Nat)=16 := by
    simpa only [a56,outer56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first56
  have b57range :
      (14≤(B (57 : Fin 228) : Nat) ∧ (B 57 : Nat)≤15) ∨
      (9≤(B (57 : Fin 228) : Nat) ∧ (B 57 : Nat)≤10) := by
    rcases b56range with small | large
    · have q56 : ((B (56 : Fin 228) : Nat)+k56)/10=0 := by omega
      apply Or.inl
      simp only [a56,q56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second56
      constructor <;> omega
    · have q56 : ((B (56 : Fin 228) : Nat)+k56)/10=1 := by omega
      apply Or.inr
      simp only [a56,q56,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second56
      constructor <;> omega
  clear first56 second56

  have e57 := h (57 : Fin 228)
  change LocalEdge false false 16 (A 57) (B 57) (A 58) (B 58) at e57
  obtain ⟨k57,hk57,first57,second57,_collar57⟩ :=
    low_arithmetic_with_collar 16 _ _ _ _ e57
  clear e57 _collar57
  have q57bound : ((B (57 : Fin 228) : Nat)+k57)/10≤1 := by
    have bb := boundB 57
    omega
  have a58range : 13≤(A (58 : Fin 228) : Nat) ∧ (A 58 : Nat)≤14 := by
    simp only [a57,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first57
    constructor <;> omega
  have e58 := h (58 : Fin 228)
  change LocalEdge true false 14 (A 58) (B 58) (A 59) (B 59) at e58
  obtain ⟨k58,hk58,first58,second58⟩ := high_arithmetic 14 _ _ _ _ e58
  clear e58
  have q58bound : ((B (58 : Fin 228) : Nat)+k58)/10≤1 := by
    have bb := boundB 58
    omega
  have outer58 : ((A (58 : Fin 228) : Nat)+
      ((B (58 : Fin 228) : Nat)+k58)/10)/10=1 := by omega
  have a58 : (A (58 : Fin 228) : Nat)=14 := by
    simp only [a59,outer58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
      at first58
    omega
  have q57 : ((B (57 : Fin 228) : Nat)+k57)/10=1 := by
    simp only [a57,a58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at first57
    omega
  have b58range :
      (9≤(B (58 : Fin 228) : Nat) ∧ (B 58 : Nat)≤12) ∨
      (B (58 : Fin 228) : Nat)≤2 := by
    simp only [a57,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second57
    rcases b57range with large | small
    · apply Or.inl
      constructor <;> omega
    · apply Or.inr
      omega
  clear first57 second57 first58
  have b59upper : (B (59 : Fin 228) : Nat)≤8 := by
    have choices : ((B (58 : Fin 228) : Nat)+k58)/10=0 ∨
        ((B (58 : Fin 228) : Nat)+k58)/10=1 := by omega
    rcases choices with q58 | q58 <;>
      simp only [a58,q58,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] at second58 <;>
      rcases b58range with large | small <;> omega
  clear second58

  have e59 := h (59 : Fin 228)
  change LocalEdge false false 10 (A 59) (B 59) (A 60) (B 60) at e59
  obtain ⟨k59,hk59,first59,_second59,_collar59⟩ :=
    low_arithmetic_with_collar 10 _ _ _ _ e59
  clear e59 _second59 _collar59
  have q59 : ((B (59 : Fin 228) : Nat)+k59)/10=0 := by omega
  have bad60 : (A (60 : Fin 228) : Nat)=1 := by
    simpa only [a59,q59,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first59
  omega

theorem prefix_orbit_phase54_head_two_second_selection
    (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving
      (Six.value (0 : Fin 2)) A B)
    (a54 : (A (54 : Fin 228) : Nat)=2) :
    (B (54 : Fin 228) : Nat)=0 ∨ (B 54 : Nat)=2 ∨
    (B 54 : Nat)=4 ∨ (B 54 : Nat)=5 ∨ (B 54 : Nat)=6 ∨
    (B 54 : Nat)=7 ∨ (B 54 : Nat)=11 ∨ (B 54 : Nat)=13 ∨
    (B 54 : Nat)=14 ∨ (B 54 : Nat)=15 ∨ (B 54 : Nat)=16 := by
  have bb54 : (B (54 : Fin 228) : Nat)≤18 :=
    Nat.le_of_lt_succ (B (54 : Fin 228)).isLt
  have e54 := h (54 : Fin 228)
  change LocalEdge true false 2 (A 54) (B 54) (A 55) (B 55) at e54
  obtain ⟨k54,hk54,first54,second54⟩ := high_arithmetic 2 _ _ _ _ e54
  clear e54
  have q54bound : ((B (54 : Fin 228) : Nat)+k54)/10≤1 := by omega
  have outer54 : (2+((B (54 : Fin 228) : Nat)+k54)/10)/10=0 := by omega
  have a55 : (A (55 : Fin 228) : Nat)=4 := by
    simpa only [a54,outer54,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
      Nat.add_zero] using first54
  clear first54
  have b55upper : (B (55 : Fin 228) : Nat)≤9 := by
    by_cases small : (B (55 : Fin 228) : Nat)≤9
    · exact small
    · exact False.elim
        (phase55_four_high_second_impossible A B h a55 (by omega))
  have b55ne3 : (B (55 : Fin 228) : Nat)≠3 := by
    intro three
    exact phase55_four_second_three_five_impossible A B h a55 (Or.inl three)
  have b55ne5 : (B (55 : Fin 228) : Nat)≠5 := by
    intro five
    exact phase55_four_second_three_five_impossible A B h a55 (Or.inr five)
  have small54 : 2+((B (54 : Fin 228) : Nat)+k54)/10<10 := by omega
  simp only [a54,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
    Nat.mod_eq_of_lt small54] at second54
  have choices : ((B (54 : Fin 228) : Nat)+k54)/10=0 ∨
      ((B (54 : Fin 228) : Nat)+k54)/10=1 := by omega
  rcases choices with q54 | q54 <;>
    simp only [q54,Nat.reduceAdd] at second54 <;> omega

theorem right228_phase54_head_two_second_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a54 : coeff (R 54) 0=2) :
    coeff (R 54) 1=0 ∨ coeff (R 54) 1=2 ∨
    coeff (R 54) 1=4 ∨ coeff (R 54) 1=5 ∨ coeff (R 54) 1=6 ∨
    coeff (R 54) 1=7 ∨ coeff (R 54) 1=11 ∨ coeff (R 54) 1=13 ∨
    coeff (R 54) 1=14 ∨ coeff (R 54) 1=15 ∨ coeff (R 54) 1=16 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have cap54a : (capA 0 R ret (54 : Fin 228) : Nat)=2 := by
    change (R 54).headD 0=2
    simpa only [coeff_zero] using a54
  have chosen := prefix_orbit_phase54_head_two_second_selection
    (capA 0 R ret) (capB 0 R ret) orbit cap54a
  change (R 54).tail.headD 0=0 ∨ (R 54).tail.headD 0=2 ∨
    (R 54).tail.headD 0=4 ∨ (R 54).tail.headD 0=5 ∨
    (R 54).tail.headD 0=6 ∨ (R 54).tail.headD 0=7 ∨
    (R 54).tail.headD 0=11 ∨ (R 54).tail.headD 0=13 ∨
    (R 54).tail.headD 0=14 ∨ (R 54).tail.headD 0=15 ∨
    (R 54).tail.headD 0=16 at chosen
  simpa only [coeff_one] using chosen


theorem right228_phase53_prefix1010_small_third_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a53 : coeff (R 53) 0=10) (b53 : coeff (R 53) 1=10)
    (c53upper : coeff (R 53) 2≤14) :
    let c := coeff (R 53) 2
    let k := exitCarry ((R 53).drop 3).reverse (tableFrame 53).highIn
    (c=9 ∧ k=1) ∨ (c=10 ∧ k=1) ∨ (c=11 ∧ k=1) ∨
      c=12 ∨ (c=13 ∧ k=0) := by
  let c := coeff (R 53) 2
  let S := (R 53).drop 3
  let k := exitCarry S.reverse (tableFrame 53).highIn
  change (c=9 ∧ k=1) ∨ (c=10 ∧ k=1) ∨ (c=11 ∧ k=1) ∨
    c=12 ∨ (c=13 ∧ k=0)
  have hc : c≤14 := c53upper
  have hk : k≤1 := actual_suffix_bound R h (53 : Fin 228) 3
  have row53 := split_three (R 53) (hw (53 : Fin 228))
  rw [a53,b53] at row53
  change R 53=10::10::c::S at row53
  have edge53 := h 53 (by decide)
  change Accept (rightFrame (tableFrame 53) 1 1 2)
    ([10,10]++R 53) ([2,2]++R 54) at edge53
  rw [row53] at edge53
  have long54 : 3<([2,2]++R (54 : Nat)).length := by
    have hh : 3≤(R (54 : Nat)).length := hw (54 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have out54 := actual_low_value (tableFrame 53) [10,10,10] S
    ([2,2]++R 54) 10 c 1 1 2 2 rfl rfl long54 edge53
  change lowJointValue 10 c 1 k=
    (coeff (R 54) 0,coeff (R 54) 1) at out54
  have first54 := congrArg Prod.fst out54
  have second54 := congrArg Prod.snd out54
  change (10+1)%10+(10+(c+k)/10)%10=coeff (R 54) 0 at first54
  change (c+(10+1)/10)%10+(c+k)%10=coeff (R 54) 1 at second54
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at first54 second54
  have qbound : (c+k)/10≤1 := by omega
  have chosenA := (right228_phase54_head_selection R h hw).1
  have head54 : coeff (R 54) 0=2 := by
    rcases chosenA with h0 | h2 | h4 | h6 | h11 | h13 | h15 <;> omega
  have qone : (c+k)/10=1 := by omega
  have chosenB := right228_phase54_head_two_second_selection R h hw head54
  rcases chosenB with h0 | h2 | h4 | h5 | h6 | h7 | h11 |
    h13 | h14 | h15 | h16 <;> omega


end N76RightPhaseFiftyFourTwoSecondCut

#print axioms N76RightPhaseFiftyFourTwoSecondCut.prefix_orbit_phase54_head_two_second_selection
#print axioms N76RightPhaseFiftyFourTwoSecondCut.right228_phase54_head_two_second_selection
#print axioms N76RightPhaseFiftyFourTwoSecondCut.right228_phase53_prefix1010_small_third_options
