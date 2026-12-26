import P196.UniformCapGluing.RightPhaseFiftySevenThirdTwelveOneCarry
import P196.UniformCapGluing.RightPhaseSixtyOnePair46ThirdCut
import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch

/-!
Original phase57 [16,16,12] with its actual third-tail exit1 forces
four correlated fourth-column alternatives and late phase59 restrictions.
Widths at least4 are derived from that actual zero-inlet positive exit.
The proof retains the original57--61 clocks, the moving60 target, and
the same physical suffix ports. All copied supports receive zero new credit.
Source-only and uncompiled until a complete canonical native gate accepts it.
-/
namespace N76RightPhaseFiftySevenThirdTwelveFourthOptions
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightHighPairProjection N76RightLowJointProjection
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem fourth_exit
    (V : List Nat) (hv : 4≤V.length) (hi : Nat) :
    exitCarry (V.drop 3).reverse hi=
      (coeff V 3+exitCarry (V.drop 4).reverse hi)/10 := by
  have row := split_four V hv
  have suffix : V.drop 3=coeff V 3::V.drop 4 := by
    rw [row]
    rfl
  rw [suffix,reverse_exit]

private theorem accepted_right_length
    (f : CapFrame) (l d v : Nat) (Q Z : List Nat)
    (hf : Shape f) (hcap : Accept (rightFrame f l d v) Q Z) :
    Q.length=Z.length := by
  have lo : (loPad (rightFrame f l d v) Q).length=1 := by
    unfold loPad
    split
    · exact hf.lowHead0
    · exact hf.lowHead1
  have hi : (hiPad (rightFrame f l d v) Q).length=f.highLeft0.length := by
    simp only [hiPad,rightFrame,ite_self,List.length_replicate]
  have ending : (endPad (rightFrame f l d v) Q).length=f.highRight0.length := by
    unfold endPad
    split
    · rfl
    · exact hf.highRight
  have lowLength : (lowOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [lowOperand,List.length_append,digits_length,lo]
  have highLength : (highOperand (rightFrame f l d v) Q).length=Q.length+1 := by
    simp only [highOperand,List.length_append,List.length_reverse,digits_length,hi,ending]
    have hs := hf.highSum
    omega
  have targetLength :
      ((rightFrame f l d v).targetLeft++Z++(rightFrame f l d v).targetRight).length=
        Z.length+1 := by
    simp only [rightFrame,List.length_append,List.length_replicate]
    have hs := hf.targetSum
    omega
  have lengths := congrArg List.length hcap.2.2.1
  simp only [frameWindow_operands,List.length_zipWith,lowLength,highLength,
    Nat.min_eq_left (Nat.le_refl (Q.length+1)),targetLength] at lengths
  omega

private theorem actual_row_step_length
    (R : Nat → List Nat) (h : Right228 R 0) (t : Nat) (ht : t<228) :
    (R t).length=(R ((t+1)%228)).length := by
  have lengths := accepted_right_length (tableFrame (t%76))
    (sixCarry 0 t) (sixDigit 0 t) (sixValue 0 ((t+1)%228))
    ([sixValue 0 t,sixValue 0 t]++R t)
    ([sixValue 0 ((t+1)%228),sixValue 0 ((t+1)%228)]++R ((t+1)%228))
    (table_shape _ (Nat.mod_lt _ (by decide))) (h t ht)
  simp only [List.length_append,List.length_cons,List.length_nil] at lengths
  omega

private theorem actual_row_length
    (R : Nat → List Nat) (h : Right228 R 0) :
    ∀ t : Nat,t<228 → (R t).length=(R 0).length := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have ht0 : t<228 := by omega
    have step := actual_row_step_length R h t ht0
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht
    rw [hm] at step
    exact step.symm.trans (ih ht0)

private theorem zero_inlet_one_forces_width
    (V : List Nat) (j : Nat) (one : exitCarry (V.drop j).reverse 0=1) :
    j+1≤V.length := by
  by_cases enough : j+1≤V.length
  · exact enough
  · have len : (V.drop j).length=0 := by
      simp only [List.length_drop]
      omega
    have empty : V.drop j=[] := List.length_eq_zero_iff.mp len
    rw [empty] at one
    change 0=1 at one
    omega

private theorem zero_inlet_width_all
    (R : Nat → List Nat) (h : Right228 R 0) (t j : Nat)
    (ht : t<228) (one : exitCarry ((R t).drop j).reverse 0=1) :
    ∀ p : Fin 228,j+1≤(R p).length := by
  have own := zero_inlet_one_forces_width (R t) j one
  intro p
  have localLength := actual_row_length R h p p.isLt
  have sourceLength := actual_row_length R h t ht
  omega

private theorem four_bounds
    (R : Nat → List Nat) (h : Right228 R 0) (p : Fin 228)
    (hw : 4≤(R p).length) :
    coeff (R p) 0≤18 ∧ coeff (R p) 1≤18 ∧ coeff (R p) 2≤18 ∧
      coeff (R p) 3≤18 := by
  have row := split_four (R p) hw
  have hb : bounded (R p) := by
    intro x hx
    exact (h p p.isLt).1 x (by simp [hx])
  rw [row] at hb
  exact ⟨hb _ (by simp),hb _ (by simp),hb _ (by simp),hb _ (by simp)⟩

private theorem late_fourth59_options
    (d59 e59 d60 e60 k60 c61 : Nat)
    (hd59 : d59≤16) (he59 : e59≤1) (he60 : e60≤1) (hk60 : k60≤1)
    (one59 : (d59+e59)/10=1)
    (row60 : (d59+1)%10+(d59+e59)%10=d60)
    (port60 : k60=(d60+e60)/10)
    (row61 : d60%10+4+k60=c61)
    (lower61 : 9≤c61) :
    (d59=12 ∨ d59=13 ∨ d59=14 ∨ d59=16) ∧
    (d59=14 → e59=0) ∧ (d59=16 → e59=1) := by
  omega

private theorem fourth57_options_from_late59
    (d57 e57 d58 e58 k58 d59 : Nat)
    (hd57 : d57≤18) (he57 : e57≤1) (he58 : e58≤1)
    (hk58 : k58≤1) (one57 : (d57+e57)/10=1)
    (row58 : (d57+1)%10+(d57+e57)%10=d58)
    (port58 : k58=(d58+e58)/10)
    (row59 : d58%10+6+k58=d59)
    (late59 : d59=12 ∨ d59=13 ∨ d59=14 ∨ d59=16) :
    (d57=12 ∧ e57=1 ∧ d58=6 ∧ k58=0 ∧ d59=12) ∨
    (d57=13 ∧ d58=7+e57 ∧ k58=0 ∧ d59=13+e57) ∨
    (d57=14 ∧ e57=0 ∧ d58=9 ∧ e58=1 ∧ k58=1 ∧ d59=16) ∨
    (d57=17 ∧ d58=15+e57 ∧ k58=1 ∧ d59=12+e57) ∨
    (d57=18 ∧ e57=0 ∧ d58=17 ∧ k58=1 ∧ d59=14) := by
  omega

private theorem phase58_drop_six
    (L : Nat) (T : List Nat) (one : exitCarry T.reverse 1=1) :
    (window (14::14::14::14::6::9::T) 1 1 [L] [5] []).drop 6=
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,one]

theorem right228_phase58_prefix141469_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw4 : ∀ p : Fin 228,4≤(R p).length)
    (a58 : coeff (R 58) 0=14) (b58 : coeff (R 58) 1=14)
    (c58 : coeff (R 58) 2=6) (d58 : coeff (R 58) 3=9)
    (one58 : exitCarry ((R 58).drop 4).reverse (tableFrame 58).highIn=1)
    (one59 : exitCarry ((R 59).drop 4).reverse (tableFrame 59).highIn=1) :
    False := by
  let T : List Nat := (R 58).drop 4
  let U : List Nat := (R 59).drop 4
  have row58 := split_four (R 58) (hw4 (58 : Fin 228))
  rw [a58,b58,c58,d58] at row58
  change R 58=14::14::6::9::T at row58
  have row59 : R 59=coeff (R 59) 0::coeff (R 59) 1::
      coeff (R 59) 2::coeff (R 59) 3::U :=
    split_four (R 59) (hw4 (59 : Fin 228))
  have source_exit : exitCarry T.reverse 1=1 := one58
  have target_exit : exitCarry U.reverse 0=1 := one59
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge58.1 q (by simp [hq])
  let L : Nat :=
    if exitCarry (14::14::14::14::6::9::T) 1=0 then 0 else 1
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have whole58 :
      window (14::14::14::14::6::9::T) 1 1 [L] [5] []=
        ([10,10]++R 59)++[5] := by
    have whole := edge58.2.2.1
    change window (14::14::14::14::6::9::T) 1 1
      (if exitCarry (14::14::14::14::6::9::T) 1=0 then [0] else [1])
      (if exitCarry (14::14::14::14::6::9::T).reverse 1=0 then [5] else [5])
      (if exitCarry (14::14::14::14::6::9::T) 1=0 then [] else [])=
        []++([10,10]++R 59)++[5] at whole
    by_cases low : exitCarry (14::14::14::14::6::9::T) 1=0 <;>
      by_cases high : exitCarry (14::14::14::14::6::9::T).reverse 1=0
    all_goals
      simpa only [L,low,high,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 6) whole58
  change (window (14::14::14::14::6::9::T) 1 1 [L] [5] []).drop 6=
    (([10,10]++R 59)++[5]).drop 6 at tail
  rw [phase58_drop_six L T source_exit,row59] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

private theorem actual_phase60_224_next46
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a60 : coeff (R 60) 0=2) (b60 : coeff (R 60) 1=2)
    (c60 : coeff (R 60) 2=4) :
    coeff (R 61) 0=4 ∧ coeff (R 61) 1=6 := by
  let T : List Nat := (R 60).drop 3
  let K : Nat := exitCarry T.reverse (tableFrame 60).highIn
  have hk : K≤1 := actual_suffix_bound R h (60 : Fin 228) 3
  have q : (4+K)/10=0 := by omega
  have row60 := split_three (R 60) (hw (60 : Fin 228))
  rw [a60,b60,c60] at row60
  change R 60=2::2::4::T at row60
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have target61 : 3<([4,4]++R (61 : Nat)).length := by
    have width : 3≤(R (61 : Nat)).length := hw (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have first61 := actual_high_value (tableFrame 60) [2,2] (4::T)
    ([4,4]++R 61) 2 2 0 2 4 2 rfl rfl (by omega) edge60
  rw [reverse_exit] at first61
  change highPairValue 2 2 0 ((4+K)/10)=coeff (R 61) 0 at first61
  have head61 : coeff (R 61) 0=4 := by
    simpa only [q,highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using first61.symm
  have second61 := actual_high_value (tableFrame 60) [2,2,2] T
    ([4,4]++R 61) 2 4 0 2 4 3 rfl rfl target61 edge60
  change highPairValue 2 4 0 K=coeff (R 61) 1 at second61
  have next61 : coeff (R 61) 1=6 := by
    simpa only [highPairValue,q,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using second61.symm
  exact ⟨head61,next61⟩

theorem right228_phase57_prefix161612_one57_fourth_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a57 : coeff (R 57) 0=16) (b57 : coeff (R 57) 1=16)
    (c57 : coeff (R 57) 2=12)
    (one57 : exitCarry ((R 57).drop 3).reverse (tableFrame 57).highIn=1) :
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    ((D 57=12 ∧ E 57=1 ∧ D 58=6 ∧ K 58=0 ∧ D 59=12) ∨
     (D 57=13 ∧ D 58=7+E 57 ∧ K 58=0 ∧ D 59=13+E 57) ∨
     (D 57=17 ∧ D 58=15+E 57 ∧ K 58=1 ∧ D 59=12+E 57) ∨
     (D 57=18 ∧ E 57=0 ∧ D 58=17 ∧ K 58=1 ∧ D 59=14)) ∧
    (D 59=14 → E 59=0) ∧ 9≤coeff (R 61) 2 := by
  rcases N76RightPhaseFiftySevenThirdTwelveOneCarry.right228_phase57_prefix161612_one57_forces_one59
    R h hw a57 b57 c57 one57 with
    ⟨one59,⟨a58,b58,c58⟩,⟨a59,b59,c59⟩,⟨a60,b60,c60⟩⟩
  have zeroInlet57 : exitCarry ((R 57).drop 3).reverse 0=1 := one57
  have hw4 : ∀ p : Fin 228,4≤(R p).length :=
    zero_inlet_width_all R h 57 3 (by decide) zeroInlet57
  let D := fun t : Nat => coeff (R t) 3
  let T := fun t : Nat => (R t).drop 4
  let K := fun t : Nat =>
    exitCarry ((R t).drop 3).reverse (tableFrame t).highIn
  let E := fun t : Nat => exitCarry (T t).reverse (tableFrame t).highIn
  change K 57=1 at one57
  change K 59=1 at one59
  change
    ((D 57=12 ∧ E 57=1 ∧ D 58=6 ∧ K 58=0 ∧ D 59=12) ∨
     (D 57=13 ∧ D 58=7+E 57 ∧ K 58=0 ∧ D 59=13+E 57) ∨
     (D 57=17 ∧ D 58=15+E 57 ∧ K 58=1 ∧ D 59=12+E 57) ∨
     (D 57=18 ∧ E 57=0 ∧ D 58=17 ∧ K 58=1 ∧ D 59=14)) ∧
    (D 59=14 → E 59=0) ∧ 9≤coeff (R 61) 2
  have d57b : D 57≤18 := (four_bounds R h 57 (hw4 57)).2.2.2
  have e57b : E 57≤1 := actual_suffix_bound R h (57 : Fin 228) 4
  have e58b : E 58≤1 := actual_suffix_bound R h (58 : Fin 228) 4
  have e59b : E 59≤1 := actual_suffix_bound R h (59 : Fin 228) 4
  have e60b : E 60≤1 := actual_suffix_bound R h (60 : Fin 228) 4
  have k58b : K 58≤1 := actual_suffix_bound R h (58 : Fin 228) 3
  have k60b : K 60≤1 := actual_suffix_bound R h (60 : Fin 228) 3
  have rel57 : K 57=(D 57+E 57)/10 :=
    fourth_exit (R 57) (hw4 57) (tableFrame 57).highIn
  have rel58 : K 58=(D 58+E 58)/10 :=
    fourth_exit (R 58) (hw4 58) (tableFrame 58).highIn
  have rel59 : K 59=(D 59+E 59)/10 :=
    fourth_exit (R 59) (hw4 59) (tableFrame 59).highIn
  have rel60 : K 60=(D 60+E 60)/10 :=
    fourth_exit (R 60) (hw4 60) (tableFrame 60).highIn
  have target58 : 5<([14,14]++R (58 : Nat)).length := by
    have width : 4≤(R (58 : Nat)).length := hw4 (58 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have target59 : 5<([10,10]++R (59 : Nat)).length := by
    have width : 4≤(R (59 : Nat)).length := hw4 (59 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have target60 : 5<([2,2]++R (60 : Nat)).length := by
    have width : 4≤(R (60 : Nat)).length := hw4 (60 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have target61 : 5<([4,4]++R (61 : Nat)).length := by
    have width : 4≤(R (61 : Nat)).length := hw4 (61 : Fin 228)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

  have row57 := split_four (R 57) (hw4 57)
  rw [a57,b57,c57] at row57
  change R 57=16::16::12::D 57::T 57 at row57
  have edge57 := h 57 (by decide)
  change Accept (rightFrame (tableFrame 57) 1 7 14)
    ([16,16]++R 57) ([14,14]++R 58) at edge57
  rw [row57] at edge57
  have fourth58 := congrArg Prod.snd (actual_low_value (tableFrame 57)
    [16,16,16,16] (T 57) ([14,14]++R 58)
    12 (D 57) 1 7 14 4 rfl rfl target58 edge57)
  change (D 57+1)%10+(D 57+E 57)%10=D 58 at fourth58
  clear row57 edge57

  have row58 := split_four (R 58) (hw4 58)
  rw [a58,b58,c58] at row58
  change R 58=14::14::6::D 58::T 58 at row58
  have edge58 := h 58 (by decide)
  change Accept (rightFrame (tableFrame 58) 1 5 10)
    ([14,14]++R 58) ([10,10]++R 59) at edge58
  rw [row58] at edge58
  have fourth59 := actual_high_value (tableFrame 58) [14,14,14,14]
    (T 58) ([10,10]++R 59) 6 (D 58) 1 5 10 5 rfl rfl target59 edge58
  change (D 58)%10+(6+(D 58+E 58)/10)%10=D 59 at fourth59
  rw [← rel58] at fourth59
  have mod58 : (6+K 58)%10=6+K 58 := Nat.mod_eq_of_lt (by omega)
  rw [mod58] at fourth59
  have fourth59linear : (D 58)%10+6+K 58=D 59 := by omega
  have d59b : D 59≤16 := by
    have rem : (D 58)%10<10 := Nat.mod_lt _ (by decide)
    omega
  clear row58 edge58 fourth59

  have row59 := split_four (R 59) (hw4 59)
  rw [a59,b59,c59] at row59
  change R 59=10::10::11::D 59::T 59 at row59
  have edge59 := h 59 (by decide)
  change Accept (rightFrame (tableFrame 59) 1 1 2)
    ([10,10]++R 59) ([2,2]++R 60) at edge59
  rw [row59] at edge59
  have fourth60 := congrArg Prod.snd (actual_low_value (tableFrame 59)
    [10,10,10,10] (T 59) ([2,2]++R 60)
    11 (D 59) 1 1 2 4 rfl rfl target60 edge59)
  change (D 59+1)%10+(D 59+E 59)%10=D 60 at fourth60
  clear row59 edge59

  have row60 := split_four (R 60) (hw4 60)
  rw [a60,b60,c60] at row60
  change R 60=2::2::4::D 60::T 60 at row60
  have edge60 := h 60 (by decide)
  change Accept (rightFrame (tableFrame 60) 0 2 4)
    ([2,2]++R 60) ([4,4]++R 61) at edge60
  rw [row60] at edge60
  have third61 := actual_high_value (tableFrame 60) [2,2,2,2] (T 60)
    ([4,4]++R 61) 4 (D 60) 0 2 4 4 rfl rfl
    (Nat.lt_trans (by decide : 4<5) target61) edge60
  change (D 60)%10+(4+(D 60+E 60)/10)%10=coeff (R 61) 2 at third61
  rw [← rel60] at third61
  have mod60 : (4+K 60)%10=4+K 60 := Nat.mod_eq_of_lt (by omega)
  rw [mod60] at third61
  have third61linear : (D 60)%10+4+K 60=coeff (R 61) 2 := by omega
  clear row60 edge60 third61
  obtain ⟨a61,b61⟩ := actual_phase60_224_next46 R h hw a60 b60 c60
  have lower61 : 9≤coeff (R 61) 2 :=
    N76RightPhaseSixtyOnePair46ThirdCut.right228_phase61_prefix46_third_ge_nine
      R h hw a61 b61
  have late := late_fourth59_options (D 59) (E 59) (D 60) (E 60)
    (K 60) (coeff (R 61) 2) d59b e59b e60b k60b
    (rel59.symm.trans one59) fourth60 rel60 third61linear lower61
  have choices := fourth57_options_from_late59 (D 57) (E 57) (D 58) (E 58)
    (K 58) (D 59) d57b e57b e58b k58b (rel57.symm.trans one57)
    fourth58 rel58 fourth59linear late.1
  have selected :
      (D 57=12 ∧ E 57=1 ∧ D 58=6 ∧ K 58=0 ∧ D 59=12) ∨
      (D 57=13 ∧ D 58=7+E 57 ∧ K 58=0 ∧ D 59=13+E 57) ∨
      (D 57=17 ∧ D 58=15+E 57 ∧ K 58=1 ∧ D 59=12+E 57) ∨
      (D 57=18 ∧ E 57=0 ∧ D 58=17 ∧ K 58=1 ∧ D 59=14) := by
    rcases choices with v12 | v13 | v14 | v17 | v18
    · exact Or.inl v12
    · exact Or.inr (Or.inl v13)
    · rcases v14 with ⟨_,_,d58nine,e58one,_,d59sixteen⟩
      have e59one : E 59=1 := late.2.2 d59sixteen
      exact False.elim (right228_phase58_prefix141469_no_double_one
        R h hw4 a58 b58 c58 d58nine e58one e59one)
    · exact Or.inr (Or.inr (Or.inl v17))
    · exact Or.inr (Or.inr (Or.inr v18))
  exact ⟨selected,late.2.1,lower61⟩


end N76RightPhaseFiftySevenThirdTwelveFourthOptions

#print axioms N76RightPhaseFiftySevenThirdTwelveFourthOptions.right228_phase58_prefix141469_no_double_one
#print axioms N76RightPhaseFiftySevenThirdTwelveFourthOptions.right228_phase57_prefix161612_one57_fourth_options
