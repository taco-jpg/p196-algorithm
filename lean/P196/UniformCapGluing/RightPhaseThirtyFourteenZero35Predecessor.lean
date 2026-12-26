import P196.UniformCapGluing.RightPhaseThirtyFourteenZero32Coupling
import P196.UniformCapGluing.RightPhaseThirtyTwoZeroThenOne
import P196.UniformCapGluing.RightZero35SuffixRigidity
import P196.UniformCapGluing.RightZero35WindowObstruction

/-!
SOURCE ONLY, UNCOMPILED. OUTSIDE ALL FROZEN NATIVE INPUTS.

This physical predecessor cut retains the complete moving30 window and
the shared actual phase31--35 suffixes. It eliminates the finite-word
diagnostic's missing-predecessor branch and lifts the zero35 head
rigidity to the original standalone Right228 interface.

The selected source-only C14 and zero35 deductions remain explicit
dependencies. Local equal lengths are derived from the original
accepted edges; no uniform-width or extra nonempty-tail premise is
assumed. The result is a necessary actual-row case restriction, not a
complete cap exclusion or a cap construction.
-/
namespace N76RightPhaseThirtyFourteenZero35Predecessor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact private support from the retained proposal; zero new credit. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact private support from the retained proposal; zero new credit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact private support from the retained proposal; zero new credit. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact private support from the retained proposal; zero new credit. -/
private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

/- Exact private support from the retained proposal; zero new credit. -/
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

/- Exact private support from the retained proposal; zero new credit. -/
private theorem append_singleton_prefix_eq (P : List Nat) :
    ∀ (Q : List Nat) (a b : Nat), P++[a]=Q++[b] → P=Q := by
  induction P with
  | nil =>
    intro Q a b h
    cases Q with
    | nil => rfl
    | cons q Q =>
      have hn := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
  | cons p P ih =>
    intro Q a b h
    cases Q with
    | nil =>
      have hn := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at hn
      omega
    | cons q Q =>
      have hc : p::(P++[a])=q::(Q++[b]) := h
      have heads := (List.cons.inj hc).1
      have tails := ih Q a b (List.cons.inj hc).2
      rw [heads,tails]

/- Exact private support from the retained proposal; zero new credit. -/
private theorem phase31_alignment (A : List Nat) (L : Nat)
    (zero : exitCarry A.reverse 0=0) :
    window (4::4::8::11::14::9::A) 0 0 [L] [] [2] =
      [8,8,17,3,9,9]++aligned A 1 0++[L+2] := by
  rw [odd_window]
  simp only [aligned_cons,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
    List.zipWith,
    List.cons_append,List.nil_append]

private theorem phase32_prefix (B : List Nat) (L : Nat)
    (zero : exitCarry B.reverse 0=0) :
    window (8::8::17::3::9::9::B) 0 0 [L] [8] [] =
      [16,16,16,11,12,18]++window B 0 0 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
    List.cons_append,List.nil_append]

private theorem phase33_alignment (C : List Nat) (L : Nat)
    (one : exitCarry C.reverse 0=1) :
    window (16::16::16::11::12::18::C) 1 0 [L] [] [5] =
      [14,14,14,4,6,18]++aligned C 1 0++[L+5] := by
  rw [odd_window]
  simp only [aligned_cons,
    N152CarrySeparation.TerminalPrefixProduct.high_cons,one,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
    List.zipWith,List.cons_append,List.nil_append]

private theorem phase34_drop_six (D : List Nat) (L : Nat)
    (bound : exitCarry D.reverse 1≤1) :
    (window (14::14::14::4::6::18::D) 1 1 [L] [5] []).drop 6 =
      window D 1 1 [L] [8+exitCarry D.reverse 1] [] := by
  rcases carry_cases _ bound with hc|hc
  all_goals
    simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      List.drop_succ_cons,List.drop_zero,
      N152CarrySeparation.TerminalPrefixProduct.high_cons,hc,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The second cells keep the same tails and their actual reverse exits.
The zero candidate is retained here and excluded only by moving30 below. -/
private theorem second_cases
    (a c : Nat) (X Y : List Nat) (L : Nat)
    (boundB : ∀ x ∈ aligned (2::a::X) 1 0,x≤18)
    (boundX : ∀ x ∈ X,x≤18)
    (zeroX : exitCarry (a::X).reverse 0=0)
    (zeroY : exitCarry (c::Y).reverse 0=0)
    (whole : window (aligned (2::a::X) 1 0) 0 0 [L] [9] [] =
      (14::c::Y)++[5]) :
    let s := exitCarry X.reverse 0
    (a=0 ∧ c=5+s) ∨ (a=1 ∧ c=7+s) ∨
    (a=2 ∧ s=0 ∧ c=9) ∨ (a=5 ∧ c=6+s) ∨ (a=6 ∧ c=8+s) := by
  let s : Nat := exitCarry X.reverse 0
  have sbound : s≤1 :=
    exit_bound X.reverse 0 (by decide) (by simpa using boundX)
  have ax : (a+s)/10=0 := by
    simpa only [reverse_exit] using zeroX
  have asmall : a<10 := by omega
  have sumsmall : a+s<10 := by omega
  have bprefix :
      aligned (2::a::X) 1 0=5::(2*a+s)::aligned X 0 0 := by
    rw [aligned_cons,zeroX]
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    rw [aligned_cons]
    have sumhead : (a+0)%10+(a+s)%10=2*a+s := by
      rw [Nat.add_zero,Nat.mod_eq_of_lt asmall,Nat.mod_eq_of_lt sumsmall]
      omega
    change 5::((a+0)%10+(a+s)%10)::aligned X ((a+0)/10) 0 =
      5::(2*a+s)::aligned X 0 0
    rw [sumhead]
    simp only [Nat.add_zero,Nat.div_eq_of_lt asmall]
  have bbound : 2*a+s≤18 := boundB (2*a+s) (by rw [bprefix]; simp)
  have boundTail : ∀ x ∈ aligned X 0 0,x≤18 := by
    intro x hx
    exact boundB x (by rw [bprefix]; simp [hx])
  let t : Nat := exitCarry (aligned X 0 0).reverse 0
  have tbound : t≤1 :=
    exit_bound (aligned X 0 0).reverse 0 (by decide) (by simpa using boundTail)
  rw [bprefix,N152CarrySeparation.NeutralEvenBarrier.window_cons,
    N152CarrySeparation.NeutralEvenBarrier.window_cons] at whole
  have second := (List.cons.inj (List.cons.inj whole).2).1
  rw [reverse_exit] at second
  change (2*a+s)%10+(5+(2*a+s+t)/10)%10=c at second
  rw [reverse_exit] at zeroY
  have cbound : c≤9 := by omega
  change (a=0 ∧ c=5+s) ∨ (a=1 ∧ c=7+s) ∨
    (a=2 ∧ s=0 ∧ c=9) ∨ (a=5 ∧ c=6+s) ∨ (a=6 ∧ c=8+s)
  have qcases : (2*a+s+t)/10=0 ∨ (2*a+s+t)/10=1 := by omega
  rcases qcases with qzero|qone
  · rw [qzero] at second
    simp only [Nat.reduceAdd,Nat.reduceMod] at second
    omega
  · rw [qone] at second
    simp only [Nat.reduceAdd,Nat.reduceMod] at second
    omega

/-- The actual C14/zero35 branch has a sixth phase31 coefficient and
cannot use the relaxation witness's sixth coefficient zero. The four
remaining cases retain the same phase31 tail and its computed exit. -/
theorem right228_phase23_small_phase30_fourteen_zero35_predecessor_cases
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30fourteen : coeff (R 30) 2=14) :
    ∃ (a c : Nat) (X Y : List Nat),
      R 31=8::11::14::9::2::a::X ∧
      R 33=16::11::12::18::14::c::Y ∧
      exitCarry (a::X).reverse 0=0 ∧
      exitCarry (c::Y).reverse 0=0 ∧
      (let s := exitCarry X.reverse 0
       (a=1 ∧ c=7+s) ∨ (a=2 ∧ s=0 ∧ c=9) ∨
       (a=5 ∧ c=6+s) ∨ (a=6 ∧ c=8+s)) := by
  have hw3 (p : Fin 228) : 3≤(R p).length := by
    have hp := hw p
    omega
  let A : List Nat := (R 31).drop 4
  let B : List Nat := (R 32).drop 4
  let C : List Nat := (R 33).drop 4
  let D : List Nat := (R 34).drop 4
  let U : List Nat := (R 35).drop 4
  let T30 : List Nat := (R 30).drop 4
  have tailBound (p : Fin 228) : ∀ x ∈ (R p).drop 4,x≤18 := by
    intro x hx
    have hm : x∈R p := List.mem_of_mem_drop hx
    exact (h p p.isLt).1 x (by simp [hm])
  obtain ⟨_c25,_d25,_d26,_d27,_d28,_d29,d30,c31,c32,
      _e25,_e27,_e29,_zero31⟩ :=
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
  obtain ⟨_k32,d31,d32,e31,e32,e33⟩ :=
    N76RightPhaseThirtyFourteenZero32Coupling.right228_phase23_small_phase30_fourteen_zero32_coupling
      R h hw a23 b23 c23 c30fourteen
  have e35 :=
    N76RightPhaseThirtyTwoZeroThenOne.right228_phase32_prefix17399_zero32_one33_forces_zero35
      R h hw a32 b32 c32 d32 e32 e33
  have zeroA : exitCarry A.reverse 0=0 := e31
  have zeroB : exitCarry B.reverse 0=0 := e32
  have oneC : exitCarry C.reverse 0=1 := e33
  have zeroU : exitCarry U.reverse 0=0 := e35
  have boundA : ∀ x ∈ A,x≤18 := tailBound (31 : Fin 228)
  have boundB : ∀ x ∈ B,x≤18 := tailBound (32 : Fin 228)
  have boundC : ∀ x ∈ C,x≤18 := tailBound (33 : Fin 228)
  have boundD : ∀ x ∈ D,x≤18 := tailBound (34 : Fin 228)
  have bound30 : ∀ x ∈ T30,x≤18 := tailBound (30 : Fin 228)
  have e30bound : exitCarry T30.reverse 1≤1 :=
    actual_suffix_bound R h (30 : Fin 228) 4
  have e34bound : exitCarry D.reverse 1≤1 :=
    actual_suffix_bound R h (34 : Fin 228) 4
  have row30 := split_four (R 30) (hw (30 : Fin 228))
  rw [a30,b30,c30fourteen,d30] at row30
  change R 30=2::6::14::18::T30 at row30
  have row31 := split_four (R 31) (hw (31 : Fin 228))
  rw [a31,b31,c31,d31] at row31
  change R 31=8::11::14::9::A at row31
  have row32 := split_four (R 32) (hw (32 : Fin 228))
  rw [a32,b32,c32,d32] at row32
  change R 32=17::3::9::9::B at row32
  have row33 : R 33=coeff (R 33) 0::coeff (R 33) 1::
      coeff (R 33) 2::coeff (R 33) 3::C :=
    split_four (R 33) (hw (33 : Fin 228))
  have row34 : R 34=coeff (R 34) 0::coeff (R 34) 1::
      coeff (R 34) 2::coeff (R 34) 3::D :=
    split_four (R 34) (hw (34 : Fin 228))
  have row35 : R 35=coeff (R 35) 0::coeff (R 35) 1::
      coeff (R 35) 2::coeff (R 35) 3::U :=
    split_four (R 35) (hw (35 : Fin 228))

  have edge30 := h 30 (by decide)
  change Accept (rightFrame (tableFrame 30) 0 2 4)
    ([2,2]++R 30) ([4,4]++R 31) at edge30
  rw [row30] at edge30
  let L30 : Nat := if exitCarry (2::2::2::6::14::18::T30) 0=0 then 0 else 1
  have window30 :
      window (2::2::2::6::14::18::T30) 0 1 [L30] [2] [] =
        4::4::4::R 31 := by
    have whole := edge30.2.2.1
    change window (2::2::2::6::14::18::T30) 0 1
      (if exitCarry (2::2::2::6::14::18::T30) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::14::18::T30).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::14::18::T30) 0=0 then [] else []) =
        [4]++([4,4]++R 31)++[] at whole
    by_cases hl : exitCarry (2::2::2::6::14::18::T30) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::14::18::T30).reverse 1=0
    all_goals
      simpa only [L30,hl,hg,if_pos,if_neg,List.nil_append,
        List.append_nil,List.cons_append] using whole
  have suffix30 := congrArg (fun W : List Nat => W.drop 6) window30
  change (window (2::2::2::6::14::18::T30) 0 1 [L30] [2] []).drop 6 =
    (4::4::4::R 31).drop 6 at suffix30
  rw [phase30_drop_six T30 L30 e30bound,row31] at suffix30
  simp only [List.drop_succ_cons,List.drop_zero] at suffix30

  have edge31 := h 31 (by decide)
  change Accept (rightFrame (tableFrame 31) 0 4 8)
    ([4,4]++R 31) ([8,8]++R 32) at edge31
  have length31 :=
    N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier.accepted_length
      (rightFrame (tableFrame 31) 0 4 8) ([4,4]++R 31) ([8,8]++R 32)
      (by decide) edge31
  rw [row31] at edge31
  let L31 : Nat := if exitCarry (4::4::8::11::14::9::A) 0=0 then 2 else 3
  have window31 :
      window (4::4::8::11::14::9::A) 0 0 [L31] [] [2] =
        ([8,8]++R 32)++[4] := by
    have whole := edge31.2.2.1
    change window (4::4::8::11::14::9::A) 0 0
      (if exitCarry (4::4::8::11::14::9::A) 0=0 then [2] else [3])
      (if exitCarry (4::4::8::11::14::9::A).reverse 0=0 then [] else [])
      (if exitCarry (4::4::8::11::14::9::A) 0=0 then [2] else [2]) =
        []++([8,8]++R 32)++[4] at whole
    by_cases hl : exitCarry (4::4::8::11::14::9::A) 0=0 <;>
      by_cases hg : exitCarry (4::4::8::11::14::9::A).reverse 0=0
    all_goals simpa only [L31,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [phase31_alignment A L31 zeroA,row32] at window31
  simp only [List.cons_append,List.nil_append] at window31
  have tail31a := (List.cons.inj window31).2
  have tail31b := (List.cons.inj tail31a).2
  have tail31c := (List.cons.inj tail31b).2
  have tail31d := (List.cons.inj tail31c).2
  have tail31e := (List.cons.inj tail31d).2
  have boundary31 := (List.cons.inj tail31e).2
  have alignedA : aligned A 1 0=B :=
    append_singleton_prefix_eq (aligned A 1 0) B (L31+2) 4 boundary31

  have edge32 := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge32
  have length32 :=
    N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier.accepted_length
      (rightFrame (tableFrame 32) 0 8 16) ([8,8]++R 32) ([16,16]++R 33)
      (by decide) edge32
  have equalLengths : A.length=C.length := by
    rw [row31,row32] at length31
    rw [row32,row33] at length32
    simp only [List.length_append,List.length_cons,List.length_nil] at length31 length32
    omega
  rw [row32] at edge32
  let L32 : Nat := if exitCarry (8::8::17::3::9::9::B) 0=0 then 4 else 5
  have lowerL32 : 4≤L32 := by dsimp [L32]; split <;> omega
  have window32 :
      window (8::8::17::3::9::9::B) 0 0 [L32] [8] [] =
        ([16,16]++R 33)++[5] := by
    have whole := edge32.2.2.1
    change window (8::8::17::3::9::9::B) 0 0
      (if exitCarry (8::8::17::3::9::9::B) 0=0 then [4] else [5])
      (if exitCarry (8::8::17::3::9::9::B).reverse 0=0 then [8] else [8])
      (if exitCarry (8::8::17::3::9::9::B) 0=0 then [] else []) =
        []++([16,16]++R 33)++[5] at whole
    by_cases hl : exitCarry (8::8::17::3::9::9::B) 0=0 <;>
      by_cases hg : exitCarry (8::8::17::3::9::9::B).reverse 0=0
    all_goals simpa only [L32,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [phase32_prefix B L32 zeroB,row33] at window32
  simp only [List.cons_append,List.nil_append] at window32
  have tail32a := (List.cons.inj window32).2
  have tail32b := (List.cons.inj tail32a).2
  have first33 := (List.cons.inj tail32b).1
  have tail32c := (List.cons.inj tail32b).2
  have second33 := (List.cons.inj tail32c).1
  have tail32d := (List.cons.inj tail32c).2
  have third33 := (List.cons.inj tail32d).1
  have tail32e := (List.cons.inj tail32d).2
  have fourth33 := (List.cons.inj tail32e).1
  have suffix32 := (List.cons.inj tail32e).2
  have exact33 : R 33=16::11::12::18::C := by
    rw [row33,←first33,←second33,←third33,←fourth33]

  have edge33 := h 33 (by decide)
  change Accept (rightFrame (tableFrame 33) 1 7 14)
    ([16,16]++R 33) ([14,14]++R 34) at edge33
  rw [exact33] at edge33
  let L33 : Nat := if exitCarry (16::16::16::11::12::18::C) 1=0 then 5 else 6
  have window33 :
      window (16::16::16::11::12::18::C) 1 0 [L33] [] [5] =
        ([14,14]++R 34)++[10] := by
    have whole := edge33.2.2.1
    change window (16::16::16::11::12::18::C) 1 0
      (if exitCarry (16::16::16::11::12::18::C) 1=0 then [5] else [6])
      (if exitCarry (16::16::16::11::12::18::C).reverse 0=0 then [] else [])
      (if exitCarry (16::16::16::11::12::18::C) 1=0 then [5] else [5]) =
        []++([14,14]++R 34)++[10] at whole
    by_cases hl : exitCarry (16::16::16::11::12::18::C) 1=0 <;>
      by_cases hg : exitCarry (16::16::16::11::12::18::C).reverse 0=0
    all_goals simpa only [L33,hl,hg,if_pos,if_neg,List.nil_append] using whole
  rw [phase33_alignment C L33 oneC,row34] at window33
  simp only [List.cons_append,List.nil_append] at window33
  have tail33a := (List.cons.inj window33).2
  have tail33b := (List.cons.inj tail33a).2
  have first34 := (List.cons.inj tail33b).1
  have tail33c := (List.cons.inj tail33b).2
  have second34 := (List.cons.inj tail33c).1
  have tail33d := (List.cons.inj tail33c).2
  have third34 := (List.cons.inj tail33d).1
  have tail33e := (List.cons.inj tail33d).2
  have fourth34 := (List.cons.inj tail33e).1
  have boundary33 := (List.cons.inj tail33e).2
  have alignedC : aligned C 1 0=D :=
    append_singleton_prefix_eq (aligned C 1 0) D (L33+5) 10 boundary33
  have exact34 : R 34=14::4::6::18::D := by
    rw [row34,←first34,←second34,←third34,←fourth34]

  have edge34 := h 34 (by decide)
  change Accept (rightFrame (tableFrame 34) 1 5 10)
    ([14,14]++R 34) ([10,10]++R 35) at edge34
  rw [exact34] at edge34
  let L34 : Nat := if exitCarry (14::14::14::4::6::18::D) 1=0 then 0 else 1
  have window34 :
      window (14::14::14::4::6::18::D) 1 1 [L34] [5] [] =
        ([10,10]++R 35)++[5] := by
    have whole := edge34.2.2.1
    change window (14::14::14::4::6::18::D) 1 1
      (if exitCarry (14::14::14::4::6::18::D) 1=0 then [0] else [1])
      (if exitCarry (14::14::14::4::6::18::D).reverse 1=0 then [5] else [5])
      (if exitCarry (14::14::14::4::6::18::D) 1=0 then [] else []) =
        []++([10,10]++R 35)++[5] at whole
    by_cases hl : exitCarry (14::14::14::4::6::18::D) 1=0 <;>
      by_cases hg : exitCarry (14::14::14::4::6::18::D).reverse 1=0
    all_goals simpa only [L34,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have suffix34 := congrArg (fun W : List Nat => W.drop 6) window34
  change (window (14::14::14::4::6::18::D) 1 1 [L34] [5] []).drop 6 =
    (([10,10]++R 35)++[5]).drop 6 at suffix34
  rw [phase34_drop_six D L34 e34bound,row35] at suffix34
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at suffix34

  have common32 : window (aligned A 1 0) 0 0 [L32] [9] []=C++[5] := by
    rw [alignedA]
    exact suffix32
  have common34 :
      window (aligned C 1 0) 1 1 [L34]
        [8+exitCarry (aligned C 1 0).reverse 1] []=U++[5] := by
    rw [alignedC]
    exact suffix34
  have boundAligned : ∀ x ∈ aligned C 1 0,x≤18 := by
    rw [alignedC]
    exact boundD
  have zeroAligned : exitCarry (aligned A 1 0).reverse 0=0 := by
    rw [alignedA]
    exact zeroB
  obtain ⟨X,Y,rA,rC,_rD,zeroX,zeroY,_uhead⟩ :=
    N76RightZero35SuffixRigidity.aligned_shifted_zero_head_rigidity
      A C U L32 L34 boundA boundC boundAligned zeroA zeroAligned
      common32 common34 zeroU
  have tailLengths : X.length=Y.length := by
    rw [rA,rC] at equalLengths
    simp only [List.length_cons] at equalLengths
    omega
  cases X with
  | nil =>
    exfalso
    have ynil : Y=[] := List.length_eq_zero.mp (by
      simpa only [List.length_nil] using tailLengths.symm)
    subst Y
    rw [←alignedA,rA,rC] at suffix32
    change [14,L32+5]=[14,5] at suffix32
    have impossible : L32+5=5 := (List.cons.inj (List.cons.inj suffix32).2).1
    omega
  | cons a X =>
    cases Y with
    | nil =>
      simp only [List.length_cons,List.length_nil] at tailLengths
      omega
    | cons c Y =>
      have localB : ∀ x ∈ aligned (2::a::X) 1 0,x≤18 := by
        rw [←rA,alignedA]
        exact boundB
      have localX : ∀ x ∈ X,x≤18 := by
        intro x hx
        exact boundA x (by rw [rA]; simp [hx])
      have localWindow :
          window (aligned (2::a::X) 1 0) 0 0 [L32] [9] [] =
            (14::c::Y)++[5] := by
        rw [←rA,←rC,alignedA]
        exact suffix32
      have choices := second_cases a c X Y L32 localB localX zeroX zeroY localWindow
      have nonzero : a≠0 := by
        intro azero
        have forbidden := suffix30
        rw [rA,azero] at forbidden
        exact N76RightZero35WindowObstruction.shifted_prefix920_impossible
          T30 X L30 bound30 forbidden
      refine ⟨a,c,X,Y,?_,?_,zeroX,zeroY,?_⟩
      · rw [row31,rA]
      · rw [exact33,rC]
      · dsimp only at choices ⊢
        rcases choices with zero|one|two|five|six
        · exact False.elim (nonzero zero.1)
        · exact Or.inl one
        · exact Or.inr (Or.inl two)
        · exact Or.inr (Or.inr (Or.inl five))
        · exact Or.inr (Or.inr (Or.inr six))

end N76RightPhaseThirtyFourteenZero35Predecessor
#print axioms N76RightPhaseThirtyFourteenZero35Predecessor.right228_phase23_small_phase30_fourteen_zero35_predecessor_cases
