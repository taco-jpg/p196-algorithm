import P196.UniformCapGluing.RightPhaseThirtyFourteenFourthColumn
import P196.UniformCapGluing.RightPhaseThirtyTwoOneCut
import P196.UniformCapGluing.RightPhaseThirtyOneThreeZeroCut

/-!
SOURCE ONLY, UNCOMPILED.

The original phase23-small/phase30-third14 branch forces the actual
phase32 drop-three exit zero. The complete moving30 window then gives
a fourth-coefficient lower bound without assuming a fifth source cell.
The actual low31 projection forces fourth9 at phases31 and32 and zero
drop-four exits there. The finite three-zero boundary cut consequently
forces the actual phase33 drop-four exit one.

The existing Column14, OneCut and ThreeZeroCut sources remain explicit
pending dependencies. Original Right228 rotation zero, independent
phase widths at least four, all real inlets and borders are retained.
This is a higher-column carry restriction, not a whole-cap exclusion.
-/
namespace N76RightPhaseThirtyFourteenZero32Coupling
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightLowJointProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact accepted projection support; zero new mathematical credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact accepted projection support; zero new mathematical credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact accepted projection support; zero new mathematical credit. -/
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

/- Exact accepted projection support; zero new mathematical credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact support from the pending Column14 adapter; zero new credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact support from the pending Column14 adapter; zero new credit. -/
private theorem fourth_exit (V : List Nat) (hv : 4≤V.length) (i : Nat) :
    exitCarry (V.drop 3).reverse i=
      (coeff V 3+exitCarry (V.drop 4).reverse i)/10 := by
  have row := split_four V hv
  have tail : V.drop 3=coeff V 3::V.drop 4 :=
    congrArg (fun W : List Nat => W.drop 3) row
  rw [tail,reverse_exit]

/-- The shifted boundary contributes to the first coefficient even for
an empty source suffix. This avoids an extra source-width premise. -/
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

private theorem phase30_drop_six (T : List Nat) (L : Nat)
    (bound : exitCarry T.reverse 1≤1) :
    (window (2::2::2::6::14::18::T) 0 1 [L] [2] []).drop 6 =
      window T 1 1 [L] [8+exitCarry T.reverse 1] [] := by
  rcases carry_cases _ bound with hc|hc
  all_goals
    simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      List.drop_succ_cons,List.drop_zero,
      N152CarrySeparation.TerminalPrefixProduct.high_cons,hc,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The original phase30-third14 branch has actual zero drop-three exit
at phase32, fourth9 at phases31 and32, zero drop-four exits at31 and32,
and drop-four exit one at33. The last fact uses both real suffix windows
rather than independently chosen reverse-carry bits. -/
theorem right228_phase23_small_phase30_fourteen_zero32_coupling
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30fourteen : coeff (R 30) 2=14) :
    exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=0 ∧
    coeff (R 31) 3=9 ∧ coeff (R 32) 3=9 ∧
    exitCarry ((R 31).drop 4).reverse (tableFrame 31).highIn=0 ∧
    exitCarry ((R 32).drop 4).reverse (tableFrame 32).highIn=0 ∧
    exitCarry ((R 33).drop 4).reverse (tableFrame 33).highIn=1 := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by
    have lengthp := hw p
    omega
  let D := fun p : Nat => coeff (R p) 3
  let T := fun p : Nat => (R p).drop 4
  let K := fun p : Nat => exitCarry ((R p).drop 3).reverse (tableFrame p).highIn
  let E := fun p : Nat => exitCarry (T p).reverse (tableFrame p).highIn
  obtain ⟨_c25,_d25,_d26,_d27,_d28,_d29,d30,c31,c32,
      _e25,_e27,_e29,zero31⟩ :=
    N76RightPhaseThirtyFourteenFourthColumn.right228_phase23_small_phase30_fourteen_actual_fourth_column
      R h hw a23 b23 c23 c30fourteen
  have small :=
    N76RightPhaseTwentyThreeSmallToThirty.right228_phase23_prefix1013_small_to_phase30_prefix26
      R h hw3 a23 b23 c23
  dsimp only at small
  obtain ⟨_choices,_a26,_b26,_a27,_b27,_a28,_b28,_a29,_b29,
      a30,b30,_weighted,_lower30,_upper30⟩ := small
  obtain ⟨a31,b31,a32,b32,_a33,_b33,_a34,_b34,_a35,_b35,_a36,_a37⟩ :=
    N76RightPhaseThirtyFourteenTrace.right228_phase30_prefix2614_trace
      R h hw3 a30 b30 c30fourteen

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
  rw [a30,b30,c30fourteen,d30] at row30
  change R 30=2::6::14::18::T 30 at row30
  have row31 := split_four (R 31) (hw (31 : Fin 228))
  rw [a31,b31,c31] at row31
  change R 31=8::11::14::D 31::T 31 at row31

  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  let L30 : Nat := if exitCarry (2::2::2::6::14::18::T 30) 0=0 then 0 else 1
  have window30 :
      window (2::2::2::6::14::18::T 30) 0 1 [L30] [2] [] =
        4::4::4::R 31 := by
    have whole := edge30.2.2.1
    change window (2::2::2::6::14::18::T 30) 0 1
      (if exitCarry (2::2::2::6::14::18::T 30) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::14::18::T 30).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::14::18::T 30) 0=0 then [] else []) =
        [4]++([4,4]++R 31)++[] at whole
    by_cases hl : exitCarry (2::2::2::6::14::18::T 30) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::14::18::T 30).reverse 1=0
    all_goals
      simpa only [L30,hl,hg,if_pos,if_neg,List.nil_append,
        List.append_nil,List.cons_append] using whole
  have suffix30 := congrArg (fun W : List Nat => W.drop 6) window30
  change (window (2::2::2::6::14::18::T 30) 0 1 [L30] [2] []).drop 6 =
    (4::4::4::R 31).drop 6 at suffix30
  rw [phase30_drop_six (T 30) L30 e30bound,row31] at suffix30
  simp only [List.drop_succ_cons,List.drop_zero] at suffix30
  have first := congrArg (fun W : List Nat => W.headD 0) suffix30
  change (window (T 30) 1 1 [L30] [8+E 30] []).headD 0=D 31 at first
  have firstlower := shifted_head_lower (T 30) 1 1 L30 (8+E 30)
  rw [first] at firstlower
  have d31lower : 8≤D 31 := by omega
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

end N76RightPhaseThirtyFourteenZero32Coupling
#print axioms N76RightPhaseThirtyFourteenZero32Coupling.right228_phase23_small_phase30_fourteen_zero32_coupling
