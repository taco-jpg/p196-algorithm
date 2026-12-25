import P196.UniformCapGluing.RightPhaseEightPair173To20

/-!
Source-only refinement of the actual phase8 prefix [17,3,9].
The fourth-cell alternatives 9,17,18 and the original transitions8..11
give phase12 third2,4,5 with distinct fourth-cell intervals. Both outputs
of each low step and both shifted high projections retain the same
actual reverse suffix carry. The third5 case also records its forced
actual suffix history. No independent exterior ports, rank certificate,
fixed common width, cap witness or actual196 entry is assumed.
The imported Pair173 theorem and this proposal remain uncompiled.
-/
namespace N76RightPhaseEightPair1739Refinement
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76UniformCapAccounting
open N76LiteralBridge N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseEightPair173To20
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- EXACT REUSED PRIVATE SUPPORT: carry_cases -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- EXACT REUSED PRIVATE SUPPORT: reverse_exit -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- EXACT REUSED PRIVATE SUPPORT: actual_high_value -/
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

/- EXACT REUSED PRIVATE SUPPORT: actual_low_value -/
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

/- EXACT REUSED PRIVATE SUPPORT: actual_suffix_bound -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- EXACT REUSED PRIVATE SUPPORT: split_four -/
private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

private theorem fourcell_arithmetic
    (d8 c9 d9 c10 d10 c11 d11 c12 d12 k8 k9 k10 k11 : Nat)
    (hd8 : d8=9 ∨ d8=17 ∨ d8=18)
    (hk8 : k8≤1) (hk9 : k9≤1) (hk10 : k10≤1) (hk11 : k11≤1)
    (e8c : highPairValue 3 9 1 ((d8+k8)/10)=c9)
    (e8d : highPairValue 9 d8 0 k8=d9)
    (e9 : lowJointValue c9 d9 1 k9=(c10,d10))
    (e10c : highPairValue 4 c10 1 ((d10+k10)/10)=c11)
    (e10d : highPairValue c10 d10 0 k10=d11)
    (e11 : lowJointValue c11 d11 1 k11=(c12,d12)) :
    ((c12=2 ∧ 9≤d12 ∧ d12≤12) ∨
      (c12=4 ∧ 7≤d12 ∧ d12≤16) ∨
      (c12=5 ∧ 17≤d12 ∧ d12≤18)) ∧
    (c12=5 →
      d8=9 ∧ k8=1 ∧ c9=13 ∧ d9=9 ∧ k9=1 ∧
      c10=8 ∧ d10=0 ∧ c11=12 ∧ d11=8) := by
  rcases hd8 with rfl|rfl|rfl <;>
    rcases carry_cases k8 hk8 with rfl|rfl <;>
    rcases carry_cases k9 hk9 with rfl|rfl <;>
    rcases carry_cases k10 hk10 with rfl|rfl <;>
    rcases carry_cases k11 hk11 with rfl|rfl
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at e8c e8d
    subst c9
    subst d9
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e9
    rcases e9 with ⟨e9c,e9d⟩
    subst c10
    subst d10
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at e10c e10d
    subst c11
    subst d11
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e11
    rcases e11 with ⟨e11c,e11d⟩
    subst c12
    subst d12
    omega

private theorem actual_fourcell_equations
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    (coeff (R 12) 0=2 ∧ coeff (R 12) 1=0) ∧
    K 8≤1 ∧ K 9≤1 ∧ K 10≤1 ∧ K 11≤1 ∧
    highPairValue 3 9 1 ((D 8+K 8)/10)=C 9 ∧
    highPairValue 9 (D 8) 0 (K 8)=D 9 ∧
    lowJointValue (C 9) (D 9) 1 (K 9)=(C 10,D 10) ∧
    highPairValue 4 (C 10) 1 ((D 10+K 10)/10)=C 11 ∧
    highPairValue (C 10) (D 10) 0 (K 10)=D 11 ∧
    lowJointValue (C 11) (D 11) 1 (K 11)=(C 12,D 12) := by
  dsimp only
  have hw3 : ∀ p : Fin 228,3≤(R p).length :=
    fun p => Nat.le_trans (by decide : 3≤4) (hw p)
  have trace := right228_phase8_17_3_to_phase12_2_0 R h hw3 a8 b8
  have zlen (p : Fin 228) (v : Nat) : 5<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let T8 := (R 8).drop 4
  let T9 := (R 9).drop 4
  let T10 := (R 10).drop 4
  let T11 := (R 11).drop 4
  let k8 := exitCarry T8.reverse (tableFrame 8).highIn
  let k9 := exitCarry T9.reverse (tableFrame 9).highIn
  let k10 := exitCarry T10.reverse (tableFrame 10).highIn
  let k11 := exitCarry T11.reverse (tableFrame 11).highIn
  have bk8 : k8≤1 := actual_suffix_bound R h (8 : Fin 228) 4
  have bk9 : k9≤1 := actual_suffix_bound R h (9 : Fin 228) 4
  have bk10 : k10≤1 := actual_suffix_bound R h (10 : Fin 228) 4
  have bk11 : k11≤1 := actual_suffix_bound R h (11 : Fin 228) 4

  have row8 := split_four (R 8) (hw (8 : Fin 228))
  rw [a8,b8,c8] at row8
  change R 8=17::3::9::coeff (R 8) 3::T8 at row8
  have edge8 := h 8 (by decide)
  change Accept (rightFrame (tableFrame 8) 0 8 16)
    ([8,8]++R 8) ([16,16]++R 9) at edge8
  rw [row8] at edge8
  have e8c := actual_high_value (tableFrame 8) [8,8,17]
    (coeff (R 8) 3::T8) ([16,16]++R 9) 3 9 0 8 16 4
    (by rfl) (by rfl) (by have hz : 5<([16,16]++R (9 : Nat)).length := zlen (9 : Fin 228) 16; omega) edge8
  rw [reverse_exit] at e8c
  change highPairValue 3 9 1 ((coeff (R 8) 3+k8)/10)=
    coeff (R 9) 2 at e8c
  have e8d := actual_high_value (tableFrame 8) [8,8,17,3]
    T8 ([16,16]++R 9) 9 (coeff (R 8) 3) 0 8 16 5
    (by rfl) (by rfl) (zlen (9 : Fin 228) 16) edge8
  change highPairValue 9 (coeff (R 8) 3) 0 k8=coeff (R 9) 3 at e8d

  have row9 := split_four (R 9) (hw (9 : Fin 228))
  rw [trace.1.1,trace.1.2] at row9
  change R 9=16::11::coeff (R 9) 2::coeff (R 9) 3::T9 at row9
  have edge9 := h 9 (by decide)
  change Accept (rightFrame (tableFrame 9) 1 7 14)
    ([16,16]++R 9) ([14,14]++R 10) at edge9
  rw [row9] at edge9
  have e9 := actual_low_value (tableFrame 9) [16,16,16,11]
    T9 ([14,14]++R 10) (coeff (R 9) 2) (coeff (R 9) 3) 1 7 14 4
    (by rfl) (by rfl) (zlen (10 : Fin 228) 14) edge9
  change lowJointValue (coeff (R 9) 2) (coeff (R 9) 3) 1 k9=
    (coeff (R 10) 2,coeff (R 10) 3) at e9

  have row10 := split_four (R 10) (hw (10 : Fin 228))
  rw [trace.2.1.1,trace.2.1.2] at row10
  change R 10=14::4::coeff (R 10) 2::coeff (R 10) 3::T10 at row10
  have edge10 := h 10 (by decide)
  change Accept (rightFrame (tableFrame 10) 1 5 10)
    ([14,14]++R 10) ([10,10]++R 11) at edge10
  rw [row10] at edge10
  have e10c := actual_high_value (tableFrame 10) [14,14,14]
    (coeff (R 10) 3::T10) ([10,10]++R 11) 4 (coeff (R 10) 2) 1 5 10 4
    (by rfl) (by rfl) (by have hz : 5<([10,10]++R (11 : Nat)).length := zlen (11 : Fin 228) 10; omega) edge10
  rw [reverse_exit] at e10c
  change highPairValue 4 (coeff (R 10) 2) 1 ((coeff (R 10) 3+k10)/10)=
    coeff (R 11) 2 at e10c
  have e10d := actual_high_value (tableFrame 10) [14,14,14,4]
    T10 ([10,10]++R 11) (coeff (R 10) 2) (coeff (R 10) 3) 1 5 10 5
    (by rfl) (by rfl) (zlen (11 : Fin 228) 10) edge10
  change highPairValue (coeff (R 10) 2) (coeff (R 10) 3) 0 k10=
    coeff (R 11) 3 at e10d

  have row11 := split_four (R 11) (hw (11 : Fin 228))
  rw [trace.2.2.1.1,trace.2.2.1.2] at row11
  change R 11=10::9::coeff (R 11) 2::coeff (R 11) 3::T11 at row11
  have edge11 := h 11 (by decide)
  change Accept (rightFrame (tableFrame 11) 1 1 2)
    ([10,10]++R 11) ([2,2]++R 12) at edge11
  rw [row11] at edge11
  have e11 := actual_low_value (tableFrame 11) [10,10,10,9]
    T11 ([2,2]++R 12) (coeff (R 11) 2) (coeff (R 11) 3) 1 1 2 4
    (by rfl) (by rfl) (zlen (12 : Fin 228) 2) edge11
  change lowJointValue (coeff (R 11) 2) (coeff (R 11) 3) 1 k11=
    (coeff (R 12) 2,coeff (R 12) 3) at e11
  exact ⟨trace.2.2.2,bk8,bk9,bk10,bk11,e8c,e8d,e9,e10c,e10d,e11⟩

/-- Actual original228 rows with phase8 prefix[17,3,9] and fourth9,17,18
can reach phase12 only in the following three third/fourth alternatives.
These are necessary restrictions, not existence claims for any alternative. -/
theorem right228_phase8_prefix1739_fourth_options_refine_phase12
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9)
    (d8 : coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
    ((coeff (R 12) 2=2 ∧ 9≤coeff (R 12) 3 ∧ coeff (R 12) 3≤12) ∨
      (coeff (R 12) 2=4 ∧ 7≤coeff (R 12) 3 ∧ coeff (R 12) 3≤16) ∨
      (coeff (R 12) 2=5 ∧ 17≤coeff (R 12) 3 ∧ coeff (R 12) 3≤18)) := by
  obtain ⟨head,hk8,hk9,hk10,hk11,e8c,e8d,e9,e10c,e10d,e11⟩ :=
    actual_fourcell_equations R h hw a8 b8 c8
  have refined := fourcell_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _
    d8 hk8 hk9 hk10 hk11 e8c e8d e9 e10c e10d e11
  exact ⟨head.1,head.2,refined.1⟩

/-- The phase12 third5 alternative fixes two actual reverse carries and
the preceding third/fourth cells. The two carries are derived from
original rows, not independently chosen exterior ports. -/
theorem right228_phase12_third_five_forces_shared_history
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9)
    (d8 : coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18)
    (five : coeff (R 12) 2=5) :
    coeff (R 8) 3=9 ∧
    exitCarry ((R 8).drop 4).reverse (tableFrame 8).highIn=1 ∧
    coeff (R 9) 2=13 ∧ coeff (R 9) 3=9 ∧
    exitCarry ((R 9).drop 4).reverse (tableFrame 9).highIn=1 ∧
    coeff (R 10) 2=8 ∧ coeff (R 10) 3=0 ∧
    coeff (R 11) 2=12 ∧ coeff (R 11) 3=8 := by
  obtain ⟨_head,hk8,hk9,hk10,hk11,e8c,e8d,e9,e10c,e10d,e11⟩ :=
    actual_fourcell_equations R h hw a8 b8 c8
  have refined := fourcell_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _
    d8 hk8 hk9 hk10 hk11 e8c e8d e9 e10c e10d e11
  exact refined.2 five

end N76RightPhaseEightPair1739Refinement
#print axioms N76RightPhaseEightPair1739Refinement.right228_phase8_prefix1739_fourth_options_refine_phase12
#print axioms N76RightPhaseEightPair1739Refinement.right228_phase12_third_five_forces_shared_history
