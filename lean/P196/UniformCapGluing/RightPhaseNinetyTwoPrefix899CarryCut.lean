import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch
import P196.UniformCapGluing.RightPhaseNinetyThreeThirdNineCuts
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original92[8,9,9] cannot have actual drop3 reverse exit1.
Peeling the entire original92 edge gives a zero-forward residual window;
the accepted dual-nine latch forbids target drop3 reverse exit1.
The exact original93[16,18,9] core then excludes the remaining exit0 case.
Global width3 suffices. No fourth-coefficient or width4 premise is used.
Both finite and empty actual tails are retained, including target border2.
-/
namespace N76RightPhaseNinetyTwoPrefix899CarryCut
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

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem high_three
    (f : CapFrame) (u a b c l d v : Nat) (T Z : List Nat)
    (hh : f.highLeft0.length=1) (hm : f.targetLeft.length=0)
    (hz : 3≤Z.length)
    (he : Accept (rightFrame f l d v)
      (u::u::a::b::c::T) ([v,v]++Z)) :
    let k := exitCarry T.reverse f.highIn
    highPairValue u a (exitCarry [u] l) ((b+(c+k)/10)/10)=coeff Z 0 ∧
    highPairValue a b (exitCarry [u,u] l) ((c+k)/10)=coeff Z 1 ∧
    highPairValue b c (exitCarry [u,u,a] l) k=coeff Z 2 := by
  have bound : 4<([v,v]++Z).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have h0 := actual_high_value f [u] (b::c::T) ([v,v]++Z)
    u a l d v 2 hh
    (by simpa only [hm] using (show ([u] : List Nat).length+1=0+2 from rfl))
    (by omega) he
  have h1 := actual_high_value f [u,u] (c::T) ([v,v]++Z)
    a b l d v 3 hh
    (by simpa only [hm] using (show ([u,u] : List Nat).length+1=0+3 from rfl))
    (by omega) he
  have h2 := actual_high_value f [u,u,a] T ([v,v]++Z)
    b c l d v 4 hh
    (by simpa only [hm] using (show ([u,u,a] : List Nat).length+1=0+4 from rfl))
    bound he
  rw [reverse_exit,reverse_exit] at h0
  rw [reverse_exit] at h1
  exact ⟨h0,h1,h2⟩

private theorem phase92_drop_five (T : List Nat) (L : Nat)
    (hi : exitCarry T.reverse 1=1) :
    (window (8::8::8::9::9::T) 0 1 [L] [8] []).drop 5 =
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hi]

private theorem no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=9)
    (i92 : exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn=1)
    (i93 : exitCarry ((R 93).drop 3).reverse (tableFrame 17).highIn=1) :
    False := by
  let T : List Nat := (R 92).drop 3
  let U : List Nat := (R 93).drop 3
  have row92 := split_three (R 92) (hw (92 : Fin 228))
  rw [a92,b92,c92] at row92
  change R 92=8::9::9::T at row92
  have row93 :
      R 93=coeff (R 93) 0::coeff (R 93) 1::coeff (R 93) 2::U :=
    split_three (R 93) (hw (93 : Fin 228))
  have source_exit : exitCarry T.reverse 1=1 := i92
  have target_exit : exitCarry U.reverse 0=1 := i93
  have edge := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge
  rw [row92] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat :=
    if exitCarry (8::8::8::9::9::T) 0=0 then 0 else 1
  have hL : L≤9 := by
    dsimp only [L]
    split <;> decide
  have whole92 :
      window (8::8::8::9::9::T) 0 1 [L] [8] [] =
        ([16,16]++R 93)++[2] := by
    have whole := edge.2.2.1
    change window (8::8::8::9::9::T) 0 1
      (if exitCarry (8::8::8::9::9::T) 0=0 then [0] else [1])
      (if exitCarry (8::8::8::9::9::T).reverse 1=0 then [8] else [8])
      (if exitCarry (8::8::8::9::9::T) 0=0 then [] else []) =
        []++([16,16]++R 93)++[2] at whole
    by_cases hl : exitCarry (8::8::8::9::9::T) 0=0 <;>
      by_cases hi : exitCarry (8::8::8::9::9::T).reverse 1=0
    all_goals simpa only [L,hl,hi,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 5) whole92
  change (window (8::8::8::9::9::T) 0 1 [L] [8] []).drop 5 =
    (([16,16]++R 93)++[2]).drop 5 at tail
  rw [phase92_drop_five T L source_exit,row93] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

private theorem binary_not_one_zero
    (k : Nat) (hk : k≤1) (hn : k≠1) : k=0 := by
  omega

private theorem original92_nine_scalar
    (a b c : Nat)
    (steps :
      highPairValue 8 8 0 ((9+(9+1)/10)/10)=a ∧
      highPairValue 8 9 0 ((9+1)/10)=b ∧
      highPairValue 9 9 0 1=c) :
    a=16 ∧ b=18 ∧ c=9 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at steps
  exact ⟨steps.1.symm,steps.2.1.symm,steps.2.2.symm⟩

theorem right228_phase92_prefix899_exit_one_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ p : Fin 228,3≤(R p).length)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=9)
    (i92 : exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn=1) :
    False := by
  let K := exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn
  have one92 : K=1 := i92
  have row92 := split_three (R 92) (hw3 (92 : Fin 228))
  rw [a92,b92,c92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have out93 := high_three (tableFrame 16) 8 8 9 9 0 8 16
    ((R 92).drop 3) (R 93) rfl rfl (hw3 (93 : Fin 228)) edge92
  change highPairValue 8 8 0 ((9+(9+K)/10)/10)=coeff (R 93) 0 ∧
    highPairValue 8 9 0 ((9+K)/10)=coeff (R 93) 1 ∧
    highPairValue 9 9 0 K=coeff (R 93) 2 at out93
  rw [one92] at out93
  obtain ⟨a93,b93,c93⟩ := original92_nine_scalar
    (coeff (R 93) 0) (coeff (R 93) 1) (coeff (R 93) 2) out93
  have bound93 := actual_suffix_bound R h (93 : Fin 228) 3
  have not_one93 :
      exitCarry ((R 93).drop 3).reverse (tableFrame 17).highIn≠1 :=
    fun i93 => no_double_one R h hw3 a92 b92 c92 i92 i93
  have zero93 :
      exitCarry ((R 93).drop 3).reverse (tableFrame 17).highIn=0 :=
    binary_not_one_zero _ bound93 not_one93
  exact N76RightPhaseNinetyThreeThirdNineCuts.right228_phase93_prefix16189_zero_third_impossible
    R h hw3 a93 b93 c93 zero93

private theorem nonzero_third_width (V : List Nat) (hc : coeff V 2=9) :
    3≤V.length := by
  match V with
  | a::b::c::T =>
      simp only [List.length_cons]
      omega
  | [] => simp [coeff] at hc
  | [_] => simp [coeff] at hc
  | [_,_] => simp [coeff] at hc

private theorem fourth_exit (V : List Nat) (hw : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  match V with
  | a::b::c::d::T => exact reverse_exit d T i
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem original92_zero_scalar
    (a b c : Nat)
    (steps :
      highPairValue 8 8 0 ((9+(9+0)/10)/10)=a ∧
      highPairValue 8 9 0 ((9+0)/10)=b ∧
      highPairValue 9 9 0 0=c) :
    a=16 ∧ b=17 ∧ c=18 := by
  simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero] at steps
  exact ⟨steps.1.symm,steps.2.1.symm,steps.2.2.symm⟩

/-- The surviving original92 branch derives its own width and next prefix. -/
theorem right228_phase92_prefix899_necessary_shape
    (R : Nat → List Nat) (h : Right228 R 0)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=9) :
    (∀ p : Fin 228,4≤(R p).length) ∧
    exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn=0 ∧
    coeff (R 92) 3+
      exitCarry ((R 92).drop 4).reverse (tableFrame 16).highIn≤9 ∧
    coeff (R 93) 0=16 ∧ coeff (R 93) 1=17 ∧ coeff (R 93) 2=18 := by
  have local3 : 3≤(R 92).length := nonzero_third_width (R 92) c92
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (92 : Fin 228) 3 local3
  have bound92 := actual_suffix_bound R h (92 : Fin 228) 3
  have not_one92 :
      exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn≠1 :=
    fun one92 => right228_phase92_prefix899_exit_one_impossible
      R h hw3 a92 b92 c92 one92
  have zero92 :
      exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn=0 :=
    binary_not_one_zero _ bound92 not_one92
  have local4 : 4≤(R 92).length := by
    cases ht : (R 92).drop 3 with
    | nil =>
        have impossible := zero92
        change exitCarry ((R 92).drop 3).reverse 1=0 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw4 : ∀ p : Fin 228,4≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (92 : Fin 228) 4 local4
  have fourthRelation := fourth_exit (R 92) local4 (tableFrame 16).highIn
  rw [zero92] at fourthRelation
  have fourthSmall :
      coeff (R 92) 3+
        exitCarry ((R 92).drop 4).reverse (tableFrame 16).highIn≤9 := by
    omega
  let K := exitCarry ((R 92).drop 3).reverse (tableFrame 16).highIn
  have zeroK : K=0 := zero92
  have row92 := split_three (R 92) (hw3 (92 : Fin 228))
  rw [a92,b92,c92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have out93 := high_three (tableFrame 16) 8 8 9 9 0 8 16
    ((R 92).drop 3) (R 93) rfl rfl (hw3 (93 : Fin 228)) edge92
  change highPairValue 8 8 0 ((9+(9+K)/10)/10)=coeff (R 93) 0 ∧
    highPairValue 8 9 0 ((9+K)/10)=coeff (R 93) 1 ∧
    highPairValue 9 9 0 K=coeff (R 93) 2 at out93
  rw [zeroK] at out93
  obtain ⟨a93,b93,c93⟩ := original92_zero_scalar
    (coeff (R 93) 0) (coeff (R 93) 1) (coeff (R 93) 2) out93
  exact ⟨hw4,zero92,fourthSmall,a93,b93,c93⟩

#print axioms right228_phase92_prefix899_exit_one_impossible
#print axioms right228_phase92_prefix899_necessary_shape
end N76RightPhaseNinetyTwoPrefix899CarryCut
