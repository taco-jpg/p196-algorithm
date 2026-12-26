import P196.UniformCapGluing.RightPhaseThirtyFiveFourthColumn
import P196.UniformCapGluing.RightPhaseThirtyTwoOneCut
import P196.UniformCapGluing.RightPhaseThirtyOneThreeZeroCut

/-!
SOURCE ONLY, UNCOMPILED.
Actual phase30 prefix[2,6,5] has the same forced phase31..33 suffix
coupling as the separate third14 branch: K32=0, D31=D32=9,
E31=E32=0, E33=1. No phase23 premise is needed.
The complete moving30 window is used in both D30=9,E30=0 and D30=18
cases, including an empty source suffix, so no fifth-cell assumption
is added. Original Right228 R0 and independently varying widths>=4 remain.
Copied generic trace, projections and shifted-head support have zero new
mathematical credit. This does not exclude the full branch or decide196.
-/
namespace N76RightPhaseThirtyFiveZero32Coupling
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapPrefixGraph N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact reused private support: carry_cases; zero new credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact reused private support: reverse_exit; zero new credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused private support: actual_low_value; zero new credit. -/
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

/- Exact reused private support: actual_suffix_bound; zero new credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused private support: split_four; zero new credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact reused private support: fourth_exit; zero new credit. -/
private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

/- Exact reused private support: shifted_head_lower; zero new credit. -/
private theorem shifted_head_lower (T : List Nat) (l i L b : Nat) :
    b≤(window T l i [L] [b] []).headD 0 := by
  cases T with
  | nil =>
    change b≤L+b
    omega
  | cons q T =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    change b≤(q+l)%10+b
    omega

/- Exact reused private support: returning_right; zero new credit. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused private support: actual_high_value; zero new credit. -/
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

/- Exact reused private support: split_three; zero new credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused private support: coeff_zero; zero new credit. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused private support: coeff_one; zero new credit. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

private theorem phase30_five_eighteen_suffix (T : List Nat) (L : Nat)
    (bound : exitCarry T.reverse 1≤1) :
    (window (2::2::2::6::5::18::T) 0 1 [L] [2] []).drop 6 =
      window T 1 1 [L] [8+exitCarry T.reverse 1] [] := by
  rcases carry_cases _ bound with hc|hc
  all_goals
    simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      List.drop_succ_cons,List.drop_zero,
      N152CarrySeparation.TerminalPrefixProduct.high_cons,hc,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

private theorem phase30_five_nine_suffix (T : List Nat) (L : Nat)
    (zero : exitCarry T.reverse 1=0) :
    (window (2::2::2::6::5::9::T) 0 1 [L] [2] []).drop 6 =
      window T 0 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- Actual higher-column suffix coupling in the original phase30-third5 branch.
No earlier phase23 discriminator or common phase width is assumed. -/
theorem right228_phase30_prefix265_zero32_coupling
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a30 : coeff (R 30) 0=2) (b30 : coeff (R 30) 1=6)
    (c30five : coeff (R 30) 2=5) :
    exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=0 ∧
    coeff (R 31) 3=9 ∧ coeff (R 32) 3=9 ∧
    exitCarry ((R 31).drop 4).reverse (tableFrame 31).highIn=0 ∧
    exitCarry ((R 32).drop 4).reverse (tableFrame 32).highIn=0 ∧
    exitCarry ((R 33).drop 4).reverse (tableFrame 33).highIn=1 := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by
    have lengthp := hw p
    omega
  have zlen (p : Nat) (hp : p<228) (v : Nat) :
      5<([v,v]++R p).length := by
    have lengthp : 4≤(R p).length := hw ⟨p,hp⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let D := fun p : Nat => coeff (R p) 3
  let S := fun p : Nat => (R p).drop 3
  let T := fun p : Nat => (R p).drop 4
  let K := fun p : Nat => exitCarry (S p).reverse (tableFrame p).highIn
  let E := fun p : Nat => exitCarry (T p).reverse (tableFrame p).highIn
  obtain ⟨c31,c32,zero31,choices30⟩ :=
    N76RightPhaseThirtyFiveFourthColumn.right228_phase30_prefix265_actual_fourth_cases
      R h hw a30 b30 c30five
  have k30 : K 30≤1 := actual_suffix_bound R h (30 : Fin 228) 3
  have head30 := split_three (R 30) (hw3 (30 : Fin 228))
  rw [a30,b30,c30five] at head30
  change R 30=2::6::5::S 30 at head30
  have edge30head := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30head
  rw [head30] at edge30head
  have first := actual_high_value (tableFrame 30) [2,2] (5::S 30)
    ([4,4]++R 31) 2 6 0 2 4 2
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30head
  rw [reverse_exit] at first
  change 6+(2+(6+(5+K 30)/10)/10)%10=coeff (R 31) 0 at first
  have quotient30 : (5+K 30)/10=0 := by omega
  rw [quotient30] at first
  have a31 : coeff (R 31) 0=8 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using first.symm
  have second := actual_high_value (tableFrame 30) [2,2,2] (S 30)
    ([4,4]++R 31) 6 5 0 2 4 3
    (by rfl) (by rfl) (by have hz := zlen 31 (by decide) 4; omega) edge30head
  change 5%10+(6+(5+K 30)/10)%10=coeff (R 31) 1 at second
  rw [quotient30] at second
  have b31 : coeff (R 31) 1=11 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using second.symm
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw3
  have first31 : (capA 0 R ret (31 : Fin 228) : Nat)=8 := by
    change (R 31).headD 0=8
    simpa only [coeff_zero] using a31
  have second31 : (capB 0 R ret (31 : Fin 228) : Nat)=11 := by
    change (R 31).tail.headD 0=11
    simpa only [coeff_one] using b31
  have trace := N76RightPhaseThirtyFourteenTrace.prefix_orbit_phase31_eight_eleven_trace
    (capA 0 R ret) (capB 0 R ret) orbit first31 second31
  change
    (R 32).headD 0=17 ∧ (R 32).tail.headD 0=3 ∧
    (R 33).headD 0=16 ∧ (R 33).tail.headD 0=11 ∧
    (R 34).headD 0=14 ∧ (R 34).tail.headD 0=4 ∧
    (R 35).headD 0=10 ∧ (R 35).tail.headD 0=9 ∧
    (R 36).headD 0=2 ∧ (R 37).headD 0=4 at trace
  have converted :
      coeff (R 32) 0=17 ∧ coeff (R 32) 1=3 ∧
      coeff (R 33) 0=16 ∧ coeff (R 33) 1=11 ∧
      coeff (R 34) 0=14 ∧ coeff (R 34) 1=4 ∧
      coeff (R 35) 0=10 ∧ coeff (R 35) 1=9 ∧
      coeff (R 36) 0=2 ∧ coeff (R 37) 0=4 := by
    simpa only [coeff_zero,coeff_one] using trace
  obtain ⟨a32,b32,a33,b33,a34,b34,a35,b35,a36,_a37⟩ := converted
  have k31zero : K 31=0 := zero31
  have k32bound : K 32≤1 := actual_suffix_bound R h (32 : Fin 228) 3
  have notone32 : K 32≠1 := by
    intro one
    exact N76RightPhaseThirtyTwoOneCut.right228_phase32_prefix1739_one_impossible
      R h hw3 a32 b32 c32 one
  have k32zero : K 32=0 := by omega
  have e30bound : E 30≤1 := actual_suffix_bound R h (30 : Fin 228) 4
  have e31bound : E 31≤1 := actual_suffix_bound R h (31 : Fin 228) 4
  have e32bound : E 32≤1 := actual_suffix_bound R h (32 : Fin 228) 4
  have e33bound : E 33≤1 := actual_suffix_bound R h (33 : Fin 228) 4
  have rel31 : K 31=(D 31+E 31)/10 :=
    fourth_exit (R 31) (hw (31 : Fin 228)) (tableFrame 31).highIn
  have rel32 : K 32=(D 32+E 32)/10 :=
    fourth_exit (R 32) (hw (32 : Fin 228)) (tableFrame 32).highIn
  have row30 := split_four (R 30) (hw (30 : Fin 228))
  rw [a30,b30,c30five] at row30
  change R 30=2::6::5::D 30::T 30 at row30
  have row31 := split_four (R 31) (hw (31 : Fin 228))
  rw [a31,b31,c31] at row31
  change R 31=8::11::14::D 31::T 31 at row31
  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  let L30 : Nat := if exitCarry (2::2::2::6::5::D 30::T 30) 0=0 then 0 else 1
  have window30 :
      window (2::2::2::6::5::D 30::T 30) 0 1 [L30] [2] [] =
        4::4::4::R 31 := by
    have whole := edge30.2.2.1
    change window (2::2::2::6::5::D 30::T 30) 0 1
      (if exitCarry (2::2::2::6::5::D 30::T 30) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::5::D 30::T 30).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::5::D 30::T 30) 0=0 then [] else []) =
        [4]++([4,4]++R 31)++[] at whole
    by_cases hl : exitCarry (2::2::2::6::5::D 30::T 30) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::5::D 30::T 30).reverse 1=0
    all_goals
      simpa only [L30,hl,hg,if_pos,if_neg,List.nil_append,
        List.append_nil,List.cons_append] using whole
  have d31lower : 8≤D 31 := by
    rcases choices30 with hnine|eighteen
    · have d30nine : D 30=9 := hnine.1
      have e30zero : exitCarry (T 30).reverse 1=0 := hnine.2
      have suffix30 := congrArg (fun W : List Nat => W.drop 6) window30
      change (window (2::2::2::6::5::D 30::T 30) 0 1 [L30] [2] []).drop 6 =
        (4::4::4::R 31).drop 6 at suffix30
      rw [d30nine,phase30_five_nine_suffix (T 30) L30 e30zero,row31] at suffix30
      simp only [List.drop_succ_cons,List.drop_zero] at suffix30
      have first := congrArg (fun W : List Nat => W.headD 0) suffix30
      change (window (T 30) 0 1 [L30] [9] []).headD 0=D 31 at first
      have firstlower := shifted_head_lower (T 30) 0 1 L30 9
      rw [first] at firstlower
      omega
    · have d30eighteen : D 30=18 := eighteen
      have suffix30 := congrArg (fun W : List Nat => W.drop 6) window30
      change (window (2::2::2::6::5::D 30::T 30) 0 1 [L30] [2] []).drop 6 =
        (4::4::4::R 31).drop 6 at suffix30
      rw [d30eighteen,phase30_five_eighteen_suffix (T 30) L30 e30bound,row31] at suffix30
      simp only [List.drop_succ_cons,List.drop_zero] at suffix30
      have first := congrArg (fun W : List Nat => W.headD 0) suffix30
      change (window (T 30) 1 1 [L30] [8+E 30] []).headD 0=D 31 at first
      have firstlower := shifted_head_lower (T 30) 1 1 L30 (8+E 30)
      rw [first] at firstlower
      omega
  have d31upper : D 31≤9 := by omega
  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  rw [row31] at edge31
  have length32 : 4≤(R (32 : Nat)).length := hw (32 : Fin 228)
  have zlen32 : 5<([8,8]++R (32 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fourth31 := actual_low_value (tableFrame 31) [4,4,8,11] (T 31)
    ([8,8]++R 32) 14 (D 31) 0 4 8 4
    (by rfl) (by rfl) zlen32 edge31
  change lowJointValue 14 (D 31) 1 (E 31)=
    (coeff (R 32) 2,D 32) at fourth31
  have second := congrArg Prod.snd fourth31
  change (D 31+1)%10+(D 31+E 31)%10=D 32 at second
  have notEight : D 31≠8 := by
    intro eight
    rw [eight] at second
    have lower32 : 17≤D 32 := by omega
    omega
  have d31nine : D 31=9 := by omega
  have zeroE31 : E 31=0 := by omega
  rw [d31nine,zeroE31] at second
  have d32nine : D 32=9 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using second.symm
  have zeroE32 : E 32=0 := by omega
  have notzeroE33 : E 33≠0 := by
    intro zero
    exact N76RightPhaseThirtyOneThreeZeroCut.right228_phase31_prefix811149_no_three_zero
      R h hw a31 b31 c31 d31nine zeroE31 zeroE32 zero
  have oneE33 : E 33=1 := by omega
  exact ⟨k32zero,d31nine,d32nine,zeroE31,zeroE32,oneE33⟩

end N76RightPhaseThirtyFiveZero32Coupling
#print axioms N76RightPhaseThirtyFiveZero32Coupling.right228_phase30_prefix265_zero32_coupling
