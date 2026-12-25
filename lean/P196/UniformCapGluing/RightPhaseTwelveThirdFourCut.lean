import P196.UniformCapGluing.RightPhaseTwelvePrefix204
import P196.UniformCapGluing.RightPhaseTwelveThirdFiveCut

/-!
Uncompiled symbolic restriction of the remaining actual phase12 third4 branch.
The existing prefix204 trace and prefix699 exclusion are reused. A distinct
phase16 prefix[6,8,10] obstruction keeps both high18 suffix exits and the
original finite boundary, then invokes the accepted generic OddStrict latch.
Consequently phase12 prefix[2,0,4] with fourth7..16 requires fourth10..15.
Revision3 generalizes the actual dual-nine obstruction to head16=6 and
phase17 second coefficient14, with no phase16 second/third restriction.
The five prior public statements remain, and actual pair(6,17) is excluded.
Every carry is still the reverse exit of the same original drop3 suffix.
Revision4 also excludes actual pair(6,5) and refines fourth10..15 to
an exact phase16 split, retaining the original phase13/15 drop4 exits.
No independent ports, fixed common width, row identification, rank/019,
q14 assumption, cap existence/exhaustion or actual196 entry is introduced.
All copied support retains its source provenance; only the new public
statements are proposed here. No compiler, evaluator, graph or solver ran.
-/
namespace N76RightPhaseTwelveThirdFourCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76UniformCapAccounting
open N76LiteralBridge N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
open N76RightPhaseTwelvePrefix204 N76RightPhaseTwelveThirdFiveCut
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact reused support: carry_cases. -/
private theorem carry_cases (k : Nat) (hk : k≤1) : k=0 ∨ k=1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
      have hz : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hk)
      subst k
      exact Or.inr rfl

/- Exact reused support: high_arithmetic. -/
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

/- Exact reused support: low_arithmetic. -/
private theorem low_arithmetic (u a b y z : Nat)
    (h : LocalEdge false false u a b y z) :
    ∃ k : Nat, k≤1 ∧
      y=(a+u/10)%10+(a+(b+k)/10)%10 ∧
      z=(b+(a+u/10)/10)%10+(b+k)%10 := by
  rcases h with ⟨e,k,_he,hk,_hm,hs⟩
  by_cases hc : (u+(a+(b+k)/10)/10)%10=(u+u/10)%10
  · have hp :
        (a+u/10)%10+(a+(b+k)/10)%10=y ∧
        (b+(a+u/10)/10)%10+(b+k)%10=z := by
      simpa [localStep,hc] using hs
    exact ⟨k,hk,hp.1.symm,hp.2.symm⟩
  · simp [localStep,hc] at hs

/- Exact reused support: returning_right. -/
private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
    Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/- Exact reused support: reverse_exit. -/
private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/- Exact reused support: actual_high_value. -/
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

/- Exact reused support: actual_low_value. -/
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

/- Exact reused support: actual_suffix_bound. -/
private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

/- Exact reused support: split_three. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/- Exact reused support: coeff_zero. -/
private theorem coeff_zero (V : List Nat) : coeff V 0=V.headD 0 := rfl

/- Exact reused support: coeff_one. -/
private theorem coeff_one (V : List Nat) : coeff V 1=V.tail.headD 0 := by
  cases V <;> rfl

/- Exact reused support: actual_local_edge. -/
private theorem actual_local_edge
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) (t : Fin 228) :
    LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
      (coeff (R t) 0) (coeff (R t) 1)
      (coeff (R ((t.val+1)%228)) 0) (coeff (R ((t.val+1)%228)) 1) := by
  have ret := returning_right R h
  have edge := returning_right_prefix_orbit (0 : Fin 2) R ret hw t
  change LocalEdge (Six.high t) (Six.moving t) (Six.value (0 : Fin 2) t)
    ((R t).headD 0) ((R t).tail.headD 0)
    ((R ((t.val+1)%228)).headD 0) ((R ((t.val+1)%228)).tail.headD 0) at edge
  simpa only [coeff_zero,coeff_one] using edge

/- Exact reused support: split_four. -/
private theorem split_four (W : List Nat) (hw : 4≤W.length) :
    W=coeff W 0::coeff W 1::coeff W 2::coeff W 3::W.drop 4 := by
  match W with
  | a::b::q::r::T => rfl
  | [] => simp at hw
  | [_] => simp at hw
  | [_,_] => simp at hw
  | [_,_,_] => simp at hw

/- Exact reused support: coeff_lt. -/
private theorem coeff_lt (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (j : Nat) : coeff (R t) j<19 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop j with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop j := by simp [he]
    have ha := hb a (List.mem_of_mem_drop hm)
    simp only [List.headD_cons]
    omega

/- Exact reused support: append_four_window. -/
private theorem append_four_window (A : List Nat) (l b : Nat)
    (hl : l≤1) (hA : ∀ a∈A,a≤18) :
    window (A++[4]) l 1 [0] [b] [] =
      window A l 0 [4+exitCarry A l] [b] [] ++ [5] := by
  induction A generalizing l b with
  | nil =>
    have hm : (4+l)%10=4+l := Nat.mod_eq_of_lt (by omega)
    simp [window,digits,exitCarry,hm]
  | cons a A ih =>
    have ha : a≤18 := hA a (by simp)
    have hb : ∀ x∈A,x≤18 := fun x hx => hA x (by simp [hx])
    have hl' : (a+l)/10≤1 := by omega
    have hg : exitCarry (A++[4]).reverse 1=exitCarry A.reverse 0 := by
      simp [List.reverse_append,exit_append,exitCarry]
    change window (a::(A++[4])) l 1 [0] [b] [] =
      window (a::A) l 0 [4+exitCarry (a::A) l] [b] [] ++ [5]
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.NeutralEvenBarrier.window_cons,hg]
    simpa only [exitCarry,List.cons_append] using
      congrArg (List.cons ((a+l)%10+b))
        (ih ((a+l)/10) ((a+exitCarry A.reverse 0)%10) hl' hb)

/- Exact reused support: boundary_four_dual_suffix_impossible. -/
private theorem boundary_four_dual_suffix_impossible (T U : List Nat)
    (bT : ∀ q∈T,q≤18)
    (hT : exitCarry T.reverse 0=1)
    (hU : exitCarry U.reverse 0=1)
    (hw : window T 0 0 [4+exitCarry T 0] [0] []=U++[5]) : False := by
  have padded := append_four_window T 0 0 (by decide) bT
  rw [hw] at padded
  apply N228ClosingPrefix174.dual_nine_latch_impossible (T++[4]) 0
    (by decide)
  · intro q hq
    rcases List.mem_append.mp hq with ht|hf
    · exact bT q ht
    · have he : q=4 := by simpa using hf
      omega
  · simpa [List.reverse_append,exit_append,exitCarry] using hT
  · rw [padded]
    simpa [List.reverse_append,exit_append,exitCarry] using hU

private theorem phase16_trace
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) :
    coeff (R 17) 0=11 ∧ coeff (R 18) 0=4 ∧
    coeff (R 19) 0=6 ∧ coeff (R 20) 0=13 ∧
    coeff (R 21) 0=12 ∧ coeff (R 22) 0=5 ∧
    9≤coeff (R 17) 1 ∧ 9≤coeff (R 19) 1 ∧
    coeff (R 21) 1≤9 := by
  have ret := returning_right R h
  have orbit := returning_right_prefix_orbit (0 : Fin 2) R ret hw
  have start : (capA 0 R ret (16 : Fin 228) : Nat)=6 := by
    change (R 16).headD 0=6
    simpa only [coeff_zero] using a16
  have trace := prefix_orbit_phase16_six_to_phase22_five
    (capA 0 R ret) (capB 0 R ret) orbit start
  change (R 17).headD 0=11 ∧ (R 18).headD 0=4 ∧
    (R 19).headD 0=6 ∧ (R 20).headD 0=13 ∧
    (R 21).headD 0=12 ∧ (R 22).headD 0=5 ∧
    9≤(R 17).tail.headD 0 ∧ 9≤(R 19).tail.headD 0 ∧
    (R 21).tail.headD 0≤9 at trace
  have ht :
      coeff (R 17) 0=11 ∧ coeff (R 18) 0=4 ∧
      coeff (R 19) 0=6 ∧ coeff (R 20) 0=13 ∧
      coeff (R 21) 0=12 ∧ coeff (R 22) 0=5 ∧
      9≤coeff (R 17) 1 ∧ 9≤coeff (R 19) 1 ∧
      coeff (R 21) 1≤9 := by
    simpa only [coeff_zero,coeff_one] using trace
  exact ht

private theorem phase16_second_eight_third_options
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=8) :
    coeff (R 16) 2=0 ∨ coeff (R 16) 2=1 ∨ coeff (R 16) 2=10 := by
  obtain ⟨a17,a18,_a19,_a20,_a21,_a22,_b17lo,b19lo,_b21hi⟩ :=
    phase16_trace R h hw a16
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 1) at hp17
  rw [a16,b16] at hp17
  have b17 : coeff (R 17) 1=14 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
  apply Classical.byContradiction
  intro none
  have qlo : 2≤coeff (R 16) 2 := by omega
  have qne : coeff (R 16) 2≠10 := by omega
  have qhi : coeff (R 16) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (16 : Fin 228) 2)
  let T16 := (R 16).drop 3
  let k16 := exitCarry T16.reverse (tableFrame 16).highIn
  have bk16 : k16≤1 := actual_suffix_bound R h (16 : Fin 228) 3
  have row16 := split_three (R 16) (hw (16 : Fin 228))
  rw [a16,b16] at row16
  change R 16=6::8::coeff (R 16) 2::T16 at row16
  have edge16 := h 16 (by decide)
  change Accept (rightFrame (tableFrame 16) 1 5 10)
    ([14,14]++R 16) ([10,10]++R 17) at edge16
  rw [row16] at edge16
  have e17 := actual_high_value (tableFrame 16) [14,14,6] T16
    ([10,10]++R 17) 8 (coeff (R 16) 2) 1 5 10 4
    (by rfl) (by rfl) (zlen (17 : Fin 228) 10) edge16
  change highPairValue 8 (coeff (R 16) 2) 0 k16=coeff (R 17) 2 at e17
  have quotient : (coeff (R 16) 2+k16)/10≤1 := by omega
  have modulo :
      (8+(coeff (R 16) 2+k16)/10)%10=8+(coeff (R 16) 2+k16)/10 := by
    apply Nat.mod_eq_of_lt
    omega
  change (coeff (R 16) 2+(8+0)/10)%10+
    (8+(coeff (R 16) 2+k16)/10)%10=coeff (R 17) 2 at e17
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,modulo] at e17
  have c17lo : 10≤coeff (R 17) 2 := by
    by_cases small : coeff (R 16) 2<10
    · have hm : coeff (R 16) 2%10=coeff (R 16) 2 :=
        Nat.mod_eq_of_lt small
      rw [hm] at e17
      omega
    · have large : 11≤coeff (R 16) 2 := by omega
      have hd : (coeff (R 16) 2+k16)/10=1 := by omega
      have hm : coeff (R 16) 2%10=coeff (R 16) 2-10 := by omega
      rw [hd,hm] at e17
      omega
  have c17hi : coeff (R 17) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (17 : Fin 228) 2)
  let T17 := (R 17).drop 3
  let k17 := exitCarry T17.reverse (tableFrame 17).highIn
  have bk17 : k17≤1 := actual_suffix_bound R h (17 : Fin 228) 3
  have row17 := split_three (R 17) (hw (17 : Fin 228))
  rw [a17,b17] at row17
  change R 17=11::14::coeff (R 17) 2::T17 at row17
  have edge17 := h 17 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 1 2)
    ([10,10]++R 17) ([2,2]++R 18) at edge17
  rw [row17] at edge17
  have pair18 := actual_low_value (tableFrame 17) [10,10,11] T17
    ([2,2]++R 18) 14 (coeff (R 17) 2) 1 1 2 3
    (by rfl) (by rfl) (zlen (18 : Fin 228) 2) edge17
  have first18 := congrArg Prod.fst pair18
  change (14+1)%10+(14+(coeff (R 17) 2+k17)/10)%10=
    coeff (R 18) 1 at first18
  have hd17 : (coeff (R 17) 2+k17)/10=1 := by omega
  simp only [hd17,Nat.reduceAdd,Nat.reduceMod] at first18
  have b18 : coeff (R 18) 1=10 := first18.symm
  have hp19 := right228_high_pair_projection R 0 h (18 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 18) 0) (coeff (R 18) 1)
    (coeff (R 19) 1) at hp19
  rw [a18,b18] at hp19
  have b19 : coeff (R 19) 1=5 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp19
  omega

private def eighteenthFrame : CapFrame :=
  ⟨0,0,0,[4],[2],[],true,true,[5],[2],[],true,true,[],[5]⟩

private theorem eighteenthFrame_eq :
    rightFrame (tableFrame 18) 0 2 4=eighteenthFrame := rfl

private theorem drop_five_eighteen (T : List Nat) (L B : Nat)
    (hk : exitCarry T.reverse 0=1) :
    (window (2::2::4::9::9::T) 0 0 [L] [B] []).drop 5 =
      window T 0 0 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

private theorem phase18_dual_suffix_impossible
    (R : Nat → List Nat) (h : Right228 R 0) (T U : List Nat)
    (h18 : R 18=4::9::9::T)
    (h19 : R 19=6::14::9::U)
    (hT : exitCarry T.reverse 0=1)
    (hU : exitCarry U.reverse 0=1) : False := by
  have edge := h 18 (by decide)
  change Accept (rightFrame (tableFrame 18) 0 2 4)
    ([2,2]++R 18) ([4,4]++R 19) at edge
  rw [h18,h19,eighteenthFrame_eq] at edge
  have bT : ∀ q∈T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  have lowBound : exitCarry T 0≤1 := exit_bound T 0 (by decide) bT
  have lowCases : exitCarry T 0=0 ∨ exitCarry T 0=1 := by omega
  have lowExit :
      exitCarry (2::2::4::9::9::T) 0=exitCarry T 0 := rfl
  have hw :
      window (2::2::4::9::9::T) 0 0 [4+exitCarry T 0] [2] [] =
        (4::4::6::14::9::U)++[5] := by
    have he := edge.2.2.1
    change frameWindow eighteenthFrame (2::2::4::9::9::T) =
      []++(4::4::6::14::9::U)++[5] at he
    rcases lowCases with hc|hc
    all_goals simpa only [frameWindow,eighteenthFrame,lowExit,hc,
      Nat.reduceAdd,Nat.one_ne_zero,if_pos,if_neg,ite_self,List.nil_append] using he
  have hd := congrArg (fun W : List Nat => W.drop 5) hw
  change (window (2::2::4::9::9::T) 0 0 [4+exitCarry T 0] [2] []).drop 5 =
    ((4::4::6::14::9::U)++[5]).drop 5 at hd
  rw [drop_five_eighteen T (4+exitCarry T 0) 2 hT] at hd
  simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hd
  exact boundary_four_dual_suffix_impossible T U bT hT hU hd

/-- The obstruction depends only on head16=6 and the actual phase17 second
coefficient14. Every suffix carry below comes from the same physical row. -/
private theorem phase16_head6_second17_fourteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b17 : coeff (R 17) 1=14) : False := by
  obtain ⟨a17,a18,a19,a20,_a21,_a22,_b17lo,b19lo,b21hi⟩ :=
    phase16_trace R h hw a16
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have zlen (p : Fin 228) (v : Nat) : 4<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have bc17 : coeff (R 17) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (17 : Fin 228) 2)
  have bc18 : coeff (R 18) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (18 : Fin 228) 2)
  have bc19 : coeff (R 19) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (19 : Fin 228) 2)
  let T17 := (R 17).drop 3
  let k17 := exitCarry T17.reverse (tableFrame 17).highIn
  have bk17 : k17≤1 := actual_suffix_bound R h (17 : Fin 228) 3
  have row17 := split_three (R 17) (hw (17 : Fin 228))
  rw [a17,b17] at row17
  change R 17=11::14::coeff (R 17) 2::T17 at row17
  have edge17 := h 17 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 1 2)
    ([10,10]++R 17) ([2,2]++R 18) at edge17
  rw [row17] at edge17
  have pair18 := actual_low_value (tableFrame 17) [10,10,11] T17
    ([2,2]++R 18) 14 (coeff (R 17) 2) 1 1 2 3
    (by rfl) (by rfl) (zlen (18 : Fin 228) 2) edge17
  change lowJointValue 14 (coeff (R 17) 2) 1 k17=
    (coeff (R 18) 1,coeff (R 18) 2) at pair18
  have q17bound : (coeff (R 17) 2+k17)/10≤1 := by omega
  have alternatives18 : coeff (R 18) 1=9 ∨ coeff (R 18) 1=10 := by
    have first18 := congrArg Prod.fst pair18
    change (14+1)%10+(14+(coeff (R 17) 2+k17)/10)%10=
      coeff (R 18) 1 at first18
    rcases carry_cases ((coeff (R 17) 2+k17)/10) q17bound with zero|one
    · rw [zero] at first18
      simp only [Nat.reduceAdd,Nat.reduceMod] at first18
      exact Or.inl first18.symm
    · rw [one] at first18
      simp only [Nat.reduceAdd,Nat.reduceMod] at first18
      exact Or.inr first18.symm
  have b18 : coeff (R 18) 1=9 := by
    rcases alternatives18 with good|bad
    · exact good
    · have hp19 := right228_high_pair_projection R 0 h (18 : Fin 228) 0
        (by rfl) hw2
      change HighPairAllowed (coeff (R 18) 0) (coeff (R 18) 1)
        (coeff (R 19) 1) at hp19
      rw [a18,bad] at hp19
      have b19 : coeff (R 19) 1=5 := by
        simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp19
      omega
  let T18 := (R 18).drop 3
  let k18 := exitCarry T18.reverse (tableFrame 18).highIn
  have bk18 : k18≤1 := actual_suffix_bound R h (18 : Fin 228) 3
  have row18 := split_three (R 18) (hw (18 : Fin 228))
  rw [a18,b18] at row18
  change R 18=4::9::coeff (R 18) 2::T18 at row18
  have edge18 := h 18 (by decide)
  change Accept (rightFrame (tableFrame 18) 0 2 4)
    ([2,2]++R 18) ([4,4]++R 19) at edge18
  rw [row18] at edge18
  have hb19 := actual_high_value (tableFrame 18) [2,2]
    (coeff (R 18) 2::T18) ([4,4]++R 19) 4 9 0 2 4 3
    (by rfl) (by rfl) (by have hz : 4<([4,4]++R (19 : Nat)).length := zlen (19 : Fin 228) 4; omega) edge18
  rw [reverse_exit] at hb19
  change highPairValue 4 9 0 ((coeff (R 18) 2+k18)/10)=
    coeff (R 19) 1 at hb19
  have hc19 := actual_high_value (tableFrame 18) [2,2,4] T18
    ([4,4]++R 19) 9 (coeff (R 18) 2) 0 2 4 4
    (by rfl) (by rfl) (zlen (19 : Fin 228) 4) edge18
  change highPairValue 9 (coeff (R 18) 2) 0 k18=
    coeff (R 19) 2 at hc19
  have q18bound : (coeff (R 18) 2+k18)/10≤1 := by omega
  let T19 := (R 19).drop 3
  let k19 := exitCarry T19.reverse (tableFrame 19).highIn
  have bk19 : k19≤1 := actual_suffix_bound R h (19 : Fin 228) 3
  have row19 := split_three (R 19) (hw (19 : Fin 228))
  rw [a19] at row19
  change R 19=6::coeff (R 19) 1::coeff (R 19) 2::T19 at row19
  have edge19 := h 19 (by decide)
  change Accept (rightFrame (tableFrame 19) 0 4 8)
    ([4,4]++R 19) ([8,8]++R 20) at edge19
  rw [row19] at edge19
  have pair20 := actual_low_value (tableFrame 19) [4,4,6] T19
    ([8,8]++R 20) (coeff (R 19) 1) (coeff (R 19) 2) 0 4 8 3
    (by rfl) (by rfl) (zlen (20 : Fin 228) 8) edge19
  change lowJointValue (coeff (R 19) 1) (coeff (R 19) 2) 0 k19=
    (coeff (R 20) 1,coeff (R 20) 2) at pair20
  have q19bound : (coeff (R 19) 2+k19)/10≤1 := by omega
  have hp21 := right228_high_pair_projection R 0 h (20 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 20) 0) (coeff (R 20) 1)
    (coeff (R 21) 1) at hp21
  have q18one : (coeff (R 18) 2+k18)/10=1 := by
    rcases carry_cases ((coeff (R 18) 2+k18)/10) q18bound with zero|one
    · have h19 := hb19
      rw [zero] at h19
      have b19 : coeff (R 19) 1=13 := by
        simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using h19.symm
      have first20 := congrArg Prod.fst pair20
      rw [b19] at first20
      change (13+0)%10+(13+(coeff (R 19) 2+k19)/10)%10=
        coeff (R 20) 1 at first20
      have alternatives20 : coeff (R 20) 1=6 ∨ coeff (R 20) 1=7 := by
        rcases carry_cases ((coeff (R 19) 2+k19)/10) q19bound with hq|hq
        · rw [hq] at first20
          simp only [Nat.reduceAdd,Nat.reduceMod] at first20
          exact Or.inl first20.symm
        · rw [hq] at first20
          simp only [Nat.reduceAdd,Nat.reduceMod] at first20
          exact Or.inr first20.symm
      rcases alternatives20 with six|seven
      · have h21 := hp21
        rw [a20,six] at h21
        have b21 : coeff (R 21) 1=10 := by
          simpa [HighPairAllowed,highPairOutputs,highPairValue] using h21
        omega
      · have h21 := hp21
        rw [a20,seven] at h21
        have b21 : coeff (R 21) 1=11 := by
          simpa [HighPairAllowed,highPairOutputs,highPairValue] using h21
        omega
    · exact one
  have b19 : coeff (R 19) 1=14 := by
    have hb := hb19
    rw [q18one] at hb
    simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hb.symm
  have c19eq : coeff (R 19) 2=coeff (R 18) 2%10 := by
    simpa only [highPairValue,q18one,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hc19.symm
  have c19lt : coeff (R 19) 2<10 := by
    rw [c19eq]
    exact Nat.mod_lt _ (by decide)
  have q19one : (coeff (R 19) 2+k19)/10=1 := by
    rcases carry_cases ((coeff (R 19) 2+k19)/10) q19bound with zero|one
    · have first20 := congrArg Prod.fst pair20
      rw [b19] at first20
      change (14+0)%10+(14+(coeff (R 19) 2+k19)/10)%10=
        coeff (R 20) 1 at first20
      rw [zero] at first20
      simp only [Nat.reduceAdd,Nat.reduceMod] at first20
      have b20 : coeff (R 20) 1=8 := first20.symm
      have h21 := hp21
      rw [a20,b20] at h21
      have b21 : coeff (R 21) 1=12 := by
        simpa [HighPairAllowed,highPairOutputs,highPairValue] using h21
      omega
    · exact one
  have c19nine : coeff (R 19) 2=9 := by omega
  have k19one : k19=1 := by omega
  have c18nine : coeff (R 18) 2=9 := by omega
  have k18one : k18=1 := by omega
  rw [c18nine] at row18
  rw [b19,c19nine] at row19
  change exitCarry T18.reverse 0=1 at k18one
  change exitCarry T19.reverse 0=1 at k19one
  exact phase18_dual_suffix_impossible R h T18 T19 row18 row19 k18one k19one

/-- The prior third1/third10 private interface is retained as a wrapper.
Its stronger phase16 second-cell hypothesis supplies the required phase17 value. -/
private theorem phase16_prefix68_third_one_or_ten_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=8)
    (_c16 : coeff (R 16) 2=1 ∨ coeff (R 16) 2=10) : False := by
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 1) at hp17
  rw [a16,b16] at hp17
  have b17 : coeff (R 17) 1=14 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
  exact phase16_head6_second17_fourteen_impossible R h hw a16 b17

/-- A head6 at actual phase16 cannot be followed by second coefficient14
at actual phase17. No phase16 second or third coefficient is prescribed. -/
theorem right228_phase16_head6_phase17_second14_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b17 : coeff (R 17) 1=14) : False := by
  exact phase16_head6_second17_fourteen_impossible R h hw a16 b17

/-- Preserved original prefix6810 endpoint, now using the shared proof. -/
theorem right228_phase16_prefix6810_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=8)
    (c16 : coeff (R 16) 2=10) : False := by
  exact phase16_prefix68_third_one_or_ten_impossible R h hw a16 b16 (Or.inr c16)

/-- The same actual prefix68 has only third0 or third1 after the new finite
suffix obstruction. Neither remaining coefficient is asserted realizable. -/
theorem right228_phase16_prefix68_third_zero_or_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=8) :
    coeff (R 16) 2=0 ∨ coeff (R 16) 2=1 := by
  rcases phase16_second_eight_third_options R h hw a16 b16 with zero|one|ten
  · exact Or.inl zero
  · exact Or.inr one
  · exact False.elim (right228_phase16_prefix6810_impossible R h hw a16 b16 ten)

private theorem phase16_prefix680_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a16 : coeff (R 16) 0=6) (b16 : coeff (R 16) 1=8)
    (_c16 : coeff (R 16) 2=0) : False := by
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 1) at hp17
  rw [a16,b16] at hp17
  have b17 : coeff (R 17) 1=14 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
  exact phase16_head6_second17_fourteen_impossible R h hw a16 b17

/-- The entire phase16 pair(6,8) is impossible for the original rows.
This strengthens the earlier third-cell restriction and preserves the
same width3 and Right228 hypotheses. -/
theorem right228_phase16_ne_6_8
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    ¬ (coeff (R 16) 0=6 ∧ coeff (R 16) 1=8) := by
  intro start
  rcases right228_phase16_prefix68_third_zero_or_one R h hw start.1 start.2
      with zero|one
  · exact phase16_prefix680_impossible R h hw start.1 start.2 zero
  · exact phase16_prefix68_third_one_or_ten_impossible R h hw
      start.1 start.2 (Or.inl one)

/-- The original phase16 pair(6,17) would force phase17 second14 by
its actual high projection, contradicting the shared-suffix obstruction. -/
theorem right228_phase16_ne_6_17
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    ¬ (coeff (R 16) 0=6 ∧ coeff (R 16) 1=17) := by
  intro start
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 1) at hp17
  rw [start.1,start.2] at hp17
  have b17 : coeff (R 17) 1=14 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
  exact right228_phase16_head6_phase17_second14_impossible R h hw start.1 b17

private theorem phase12_early_heads
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4) :
    (coeff (R 13) 0=4 ∧ coeff (R 13) 1=2 ∧ coeff (R 13) 2=4) ∧
    (coeff (R 14) 0=8 ∧ coeff (R 14) 1=4) ∧
    (coeff (R 15) 0=16 ∧ coeff (R 15) 1=12) := by
  have h12 := actual_local_edge R h hw (12 : Fin 228)
  change LocalEdge true false 2 (coeff (R 12) 0) (coeff (R 12) 1)
    (coeff (R 13) 0) (coeff (R 13) 1) at h12
  rw [a12,b12] at h12
  obtain ⟨k12,hk12,ha13,hb13⟩ := high_arithmetic _ _ _ _ _ h12
  have hq12 : (0+k12)/10=0 := by omega
  have a13 : coeff (R 13) 0=4 := by
    simpa only [hq12,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha13
  have b13 : coeff (R 13) 1=2 := by
    simpa only [hq12,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hb13
  have hc13 := right228_high_pair_projection R 0 h (12 : Fin 228) 1 (by rfl) hw
  change HighPairAllowed (coeff (R 12) 1) (coeff (R 12) 2)
    (coeff (R 13) 2) at hc13
  rw [b12,c12] at hc13
  have c13 : coeff (R 13) 2=4 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hc13

  let T13 := (R 13).drop 3
  let k13 := exitCarry T13.reverse (tableFrame 13).highIn
  have bk13 : k13≤1 := actual_suffix_bound R h (13 : Fin 228) 3
  have row13 := split_three (R 13) (hw (13 : Fin 228))
  rw [a13,b13,c13] at row13
  change R 13=4::2::4::T13 at row13
  have edge13 := h 13 (by decide)
  change Accept (rightFrame (tableFrame 13) 0 4 8)
    ([4,4]++R 13) ([8,8]++R 14) at edge13
  rw [row13] at edge13
  have len14 : 4<([8,8]++R 14).length := by
    have hh := hw (14 : Fin 228)
    change 3≤(R 14).length at hh
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair14 := actual_low_value (tableFrame 13) [4,4,4] T13
    ([8,8]++R 14) 2 4 0 4 8 3 (by rfl) (by rfl) len14 edge13
  change lowJointValue 2 4 0 k13=(coeff (R 14) 1,coeff (R 14) 2) at pair14
  have bc14 : coeff (R 14) 1=4 ∧
      (coeff (R 14) 2=8 ∨ coeff (R 14) 2=9) := by
    rcases carry_cases k13 bk13 with h0|h1
    · rw [h0] at pair14
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at pair14
      omega
    · rw [h1] at pair14
      simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at pair14
      omega
  have local13 := actual_local_edge R h hw (13 : Fin 228)
  change LocalEdge false false 4 (coeff (R 13) 0) (coeff (R 13) 1)
    (coeff (R 14) 0) (coeff (R 14) 1) at local13
  rw [a13,b13] at local13
  obtain ⟨j13,hj13,ha14,_hb14⟩ := low_arithmetic _ _ _ _ _ local13
  have hq13 : (2+j13)/10=0 := by omega
  have a14 : coeff (R 14) 0=8 := by
    simpa only [hq13,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha14

  have local14 := actual_local_edge R h hw (14 : Fin 228)
  change LocalEdge true false 8 (coeff (R 14) 0) (coeff (R 14) 1)
    (coeff (R 15) 0) (coeff (R 15) 1) at local14
  rw [a14,bc14.1] at local14
  obtain ⟨j14,hj14,ha15,hb15⟩ := high_arithmetic _ _ _ _ _ local14
  have hq14 : (4+j14)/10=0 := by omega
  have a15 : coeff (R 15) 0=16 := by
    simpa only [hq14,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using ha15
  have b15 : coeff (R 15) 1=12 := by
    simpa only [hq14,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] using hb15
  exact ⟨⟨a13,b13,c13⟩,⟨a14,bc14.1⟩,⟨a15,b15⟩⟩

private theorem bad_fourth_arithmetic
    (d12 d13 c14 d14 c15 d15 b16 c16 k12 k13 k14 k15 : Nat)
    (bad : d12=7 ∨ d12=8 ∨ d12=9 ∨ d12=16)
    (bk12 : k12≤1) (bk13 : k13≤1) (bk14 : k14≤1) (bk15 : k15≤1)
    (e12 : highPairValue 4 d12 0 k12=d13)
    (e13 : lowJointValue 4 d13 0 k13=(c14,d14))
    (e14c : highPairValue 4 c14 0 ((d14+k14)/10)=c15)
    (e14d : highPairValue c14 d14 0 k14=d15)
    (e15 : lowJointValue c15 d15 1 k15=(b16,c16)) :
    (b16=8 ∧ 2≤c16) ∨ (b16=9 ∧ c16=9) ∨ b16=10 := by
  rcases bad with rfl|rfl|rfl|rfl <;>
    rcases carry_cases k12 bk12 with rfl|rfl <;>
    rcases carry_cases k13 bk13 with rfl|rfl <;>
    rcases carry_cases k14 bk14 with rfl|rfl <;>
    rcases carry_cases k15 bk15 with rfl|rfl
  all_goals
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e12
    subst d13
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e13
    rcases e13 with ⟨e13c,e13d⟩
    subst c14
    subst d14
    simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e14c e14d
    subst c15
    subst d15
    simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e15
    rcases e15 with ⟨e15b,e15c⟩
    subst b16
    subst c16
    omega

private theorem phase12_fourth_equations
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4) :
    let C := fun t : Nat => coeff (R t) 2
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat => exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    K 12≤1 ∧ K 13≤1 ∧ K 14≤1 ∧ K 15≤1 ∧
    highPairValue 4 (D 12) 0 (K 12)=D 13 ∧
    lowJointValue 4 (D 13) 0 (K 13)=(C 14,D 14) ∧
    highPairValue 4 (C 14) 0 ((D 14+K 14)/10)=C 15 ∧
    highPairValue (C 14) (D 14) 0 (K 14)=D 15 ∧
    lowJointValue (C 15) (D 15) 1 (K 15)=(coeff (R 16) 1,C 16) := by
  dsimp only
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  obtain ⟨head13,head14,head15⟩ := phase12_early_heads R h hw3 a12 b12 c12
  have zlen (p : Fin 228) (v : Nat) : 5<([v,v]++R p).length := by
    have hp := hw p
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let T12 := (R 12).drop 4
  let T13 := (R 13).drop 4
  let T14 := (R 14).drop 4
  let T15 := (R 15).drop 4
  let k12 := exitCarry T12.reverse (tableFrame 12).highIn
  let k13 := exitCarry T13.reverse (tableFrame 13).highIn
  let k14 := exitCarry T14.reverse (tableFrame 14).highIn
  let k15 := exitCarry T15.reverse (tableFrame 15).highIn
  have bk12 : k12≤1 := actual_suffix_bound R h (12 : Fin 228) 4
  have bk13 : k13≤1 := actual_suffix_bound R h (13 : Fin 228) 4
  have bk14 : k14≤1 := actual_suffix_bound R h (14 : Fin 228) 4
  have bk15 : k15≤1 := actual_suffix_bound R h (15 : Fin 228) 4
  have row12 := split_four (R 12) (hw (12 : Fin 228))
  rw [a12,b12,c12] at row12
  change R 12=2::0::4::coeff (R 12) 3::T12 at row12
  have edge12 := h 12 (by decide)
  change Accept (rightFrame (tableFrame 12) 0 2 4)
    ([2,2]++R 12) ([4,4]++R 13) at edge12
  rw [row12] at edge12
  have e12 := actual_high_value (tableFrame 12) [2,2,2,0] T12
    ([4,4]++R 13) 4 (coeff (R 12) 3) 0 2 4 5
    (by rfl) (by rfl) (zlen (13 : Fin 228) 4) edge12
  change highPairValue 4 (coeff (R 12) 3) 0 k12=coeff (R 13) 3 at e12
  have row13 := split_four (R 13) (hw (13 : Fin 228))
  rw [head13.1,head13.2.1,head13.2.2] at row13
  change R 13=4::2::4::coeff (R 13) 3::T13 at row13
  have edge13 := h 13 (by decide)
  change Accept (rightFrame (tableFrame 13) 0 4 8)
    ([4,4]++R 13) ([8,8]++R 14) at edge13
  rw [row13] at edge13
  have e13 := actual_low_value (tableFrame 13) [4,4,4,2] T13
    ([8,8]++R 14) 4 (coeff (R 13) 3) 0 4 8 4
    (by rfl) (by rfl) (zlen (14 : Fin 228) 8) edge13
  change lowJointValue 4 (coeff (R 13) 3) 0 k13=
    (coeff (R 14) 2,coeff (R 14) 3) at e13
  have row14 := split_four (R 14) (hw (14 : Fin 228))
  rw [head14.1,head14.2] at row14
  change R 14=8::4::coeff (R 14) 2::coeff (R 14) 3::T14 at row14
  have edge14 := h 14 (by decide)
  change Accept (rightFrame (tableFrame 14) 0 8 16)
    ([8,8]++R 14) ([16,16]++R 15) at edge14
  rw [row14] at edge14
  have e14c := actual_high_value (tableFrame 14) [8,8,8]
    (coeff (R 14) 3::T14) ([16,16]++R 15) 4 (coeff (R 14) 2) 0 8 16 4
    (by rfl) (by rfl) (by have hz : 5<([16,16]++R (15 : Nat)).length := zlen (15 : Fin 228) 16; omega) edge14
  rw [reverse_exit] at e14c
  change highPairValue 4 (coeff (R 14) 2) 0 ((coeff (R 14) 3+k14)/10)=
    coeff (R 15) 2 at e14c
  have e14d := actual_high_value (tableFrame 14) [8,8,8,4] T14
    ([16,16]++R 15) (coeff (R 14) 2) (coeff (R 14) 3) 0 8 16 5
    (by rfl) (by rfl) (zlen (15 : Fin 228) 16) edge14
  change highPairValue (coeff (R 14) 2) (coeff (R 14) 3) 0 k14=
    coeff (R 15) 3 at e14d
  have row15 := split_four (R 15) (hw (15 : Fin 228))
  rw [head15.1,head15.2] at row15
  change R 15=16::12::coeff (R 15) 2::coeff (R 15) 3::T15 at row15
  have edge15 := h 15 (by decide)
  change Accept (rightFrame (tableFrame 15) 1 7 14)
    ([16,16]++R 15) ([14,14]++R 16) at edge15
  rw [row15] at edge15
  have e15 := actual_low_value (tableFrame 15) [16,16,16,12] T15
    ([14,14]++R 16) (coeff (R 15) 2) (coeff (R 15) 3) 1 7 14 3
    (by rfl) (by rfl) (by have hz : 5<([14,14]++R (16 : Nat)).length := zlen (16 : Fin 228) 14; omega) edge15
  change lowJointValue (coeff (R 15) 2) (coeff (R 15) 3) 1 k15=
    (coeff (R 16) 1,coeff (R 16) 2) at e15
  exact ⟨bk12,bk13,bk14,bk15,e12,e13,e14c,e14d,e15⟩

/-- For an actual phase12 prefix[2,0,4], the previously retained
fourth7..16 interval tightens to fourth10..15. The exclusions reuse the
existing prefix699 result and the distinct prefix6810 obstruction above. -/
theorem right228_phase12_prefix204_fourth_between_ten_and_fifteen
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4)
    (dlo : 7≤coeff (R 12) 3) (dhi : coeff (R 12) 3≤16) :
    10≤coeff (R 12) 3 ∧ coeff (R 12) 3≤15 := by
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤4) (hw p)
  obtain ⟨a16,_a17,_a18,_a19,_a20,_a21,_a22,b17lo,_b19lo,_b21hi⟩ :=
    right228_phase12_prefix204_to_phase22_five R h hw3 a12 b12 c12
  obtain ⟨bk12,bk13,bk14,bk15,e12,e13,e14c,e14d,e15⟩ :=
    phase12_fourth_equations R h hw a12 b12 c12
  apply Classical.byContradiction
  intro noInterval
  have bad : coeff (R 12) 3=7 ∨ coeff (R 12) 3=8 ∨
      coeff (R 12) 3=9 ∨ coeff (R 12) 3=16 := by omega
  have obstruction := bad_fourth_arithmetic _ _ _ _ _ _ _ _ _ _ _ _
    bad bk12 bk13 bk14 bk15 e12 e13 e14c e14d e15
  rcases obstruction with eight|nine|ten
  · have small := right228_phase16_prefix68_third_zero_or_one R h hw3 a16 eight.1
    have c16lo : 2≤coeff (R 16) 2 := eight.2
    omega
  · exact right228_phase16_prefix699_impossible R h hw3 a16 nine.1 nine.2
  · have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
      (by rfl) hw2
    change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
      (coeff (R 17) 1) at hp17
    rw [a16,ten] at hp17
    have b17 : coeff (R 17) 1=7 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
    omega

/-- Only the third4 branch is strengthened. The earlier third2 interval
is preserved verbatim; no surviving alternative is asserted realizable. -/
theorem right228_phase8_prefix1739_phase12_refined
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a8 : coeff (R 8) 0=17) (b8 : coeff (R 8) 1=3)
    (c8 : coeff (R 8) 2=9)
    (d8 : coeff (R 8) 3=9 ∨ coeff (R 8) 3=17 ∨ coeff (R 8) 3=18) :
    coeff (R 12) 0=2 ∧ coeff (R 12) 1=0 ∧
    ((coeff (R 12) 2=2 ∧ 9≤coeff (R 12) 3 ∧ coeff (R 12) 3≤12) ∨
      (coeff (R 12) 2=4 ∧ 10≤coeff (R 12) 3 ∧ coeff (R 12) 3≤15)) := by
  obtain ⟨a12,b12,branches⟩ :=
    right228_phase8_prefix1739_phase12_third_two_or_four R h hw a8 b8 c8 d8
  refine ⟨a12,b12,?_⟩
  rcases branches with two|four
  · exact Or.inl two
  · have interval := right228_phase12_prefix204_fourth_between_ten_and_fifteen
      R h hw a12 b12 four.1 four.2.1 four.2.2
    exact Or.inr ⟨four.1,interval.1,interval.2⟩

/-- Actual phase16 pair(6,5) cannot meet the subsequent head6 trace.
The low17 projection uses the single reverse exit of that same drop3 tail. -/
theorem right228_phase16_ne_6_5
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length) :
    ¬ (coeff (R 16) 0=6 ∧ coeff (R 16) 1=5) := by
  intro start
  obtain ⟨a17,a18,_a19,_a20,_a21,_a22,_b17lo,b19lo,_b21hi⟩ :=
    phase16_trace R h hw start.1
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤3) (hw p)
  have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
    (coeff (R 17) 1) at hp17
  rw [start.1,start.2] at hp17
  have b17 : coeff (R 17) 1=11 := by
    simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
  let T17 := (R 17).drop 3
  let k17 := exitCarry T17.reverse (tableFrame 17).highIn
  have bk17 : k17≤1 := actual_suffix_bound R h (17 : Fin 228) 3
  have bc17 : coeff (R 17) 2≤18 :=
    Nat.le_of_lt_succ (coeff_lt R h (17 : Fin 228) 2)
  have row17 := split_three (R 17) (hw (17 : Fin 228))
  rw [a17,b17] at row17
  change R 17=11::11::coeff (R 17) 2::T17 at row17
  have edge17 := h 17 (by decide)
  change Accept (rightFrame (tableFrame 17) 1 1 2)
    ([10,10]++R 17) ([2,2]++R 18) at edge17
  rw [row17] at edge17
  have len18 : 4<([2,2]++R 18).length := by
    have hp := hw (18 : Fin 228)
    change 3≤(R 18).length at hp
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have pair18 := actual_low_value (tableFrame 17) [10,10,11] T17
    ([2,2]++R 18) 11 (coeff (R 17) 2) 1 1 2 3
    (by rfl) (by rfl) len18 edge17
  have first18 := congrArg Prod.fst pair18
  change (11+1)%10+(11+(coeff (R 17) 2+k17)/10)%10=
    coeff (R 18) 1 at first18
  have bq17 : (coeff (R 17) 2+k17)/10≤1 := by omega
  have options18 : coeff (R 18) 1=3 ∨ coeff (R 18) 1=4 := by
    rcases carry_cases ((coeff (R 17) 2+k17)/10) bq17 with zero|one
    · rw [zero] at first18
      simp only [Nat.reduceAdd,Nat.reduceMod] at first18
      exact Or.inl first18.symm
    · rw [one] at first18
      simp only [Nat.reduceAdd,Nat.reduceMod] at first18
      exact Or.inr first18.symm
  have hp19 := right228_high_pair_projection R 0 h (18 : Fin 228) 0
    (by rfl) hw2
  change HighPairAllowed (coeff (R 18) 0) (coeff (R 18) 1)
    (coeff (R 19) 1) at hp19
  rcases options18 with three|four
  · rw [a18,three] at hp19
    have b19 : coeff (R 19) 1=7 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp19
    omega
  · rw [a18,four] at hp19
    have b19 : coeff (R 19) 1=8 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp19
    omega

private theorem surviving_fourth_arithmetic
    (d12 d13 c14 d14 c15 d15 b16 c16 k12 k13 k14 k15 : Nat)
    (dlo : 10≤d12) (dhi : d12≤15)
    (bk12 : k12≤1) (bk13 : k13≤1) (bk14 : k14≤1) (bk15 : k15≤1)
    (e12 : highPairValue 4 d12 0 k12=d13)
    (e13 : lowJointValue 4 d13 0 k13=(c14,d14))
    (e14c : highPairValue 4 c14 0 ((d14+k14)/10)=c15)
    (e14d : highPairValue c14 d14 0 k14=d15)
    (e15 : lowJointValue c15 d15 1 k15=(b16,c16))
    (not5 : b16≠5) (not8 : b16≠8)
    (not699 : ¬ (b16=9 ∧ c16=9)) (not10 : b16≠10) :
    (d12≤14 ∧ b16=6 ∧ c16+41=4*d12+2*k13+k15 ∧
      (d12=14 → k13=0)) ∨
    (d12=15 ∧ b16=7 ∧ c16=9 ∧ k13=0 ∧ k15=0) := by
  have q12 : (d12+k12)/10=1 := by omega
  have rem12 : d12%10+10=d12 := by omega
  have d13eq : d13+5=d12 := by
    have he : d12%10+5=d13 := by
      simpa only [highPairValue,q12,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using e12
    omega
  by_cases small : d12≤13
  · have d13lo : 5≤d13 := by omega
    have d13hi : d13≤8 := by omega
    have q13 : (d13+k13)/10=0 := by omega
    have r13 : d13%10=d13 := Nat.mod_eq_of_lt (by omega)
    have r13k : (d13+k13)%10=d13+k13 := Nat.mod_eq_of_lt (by omega)
    have pair14 : (8,d13+(d13+k13))=(c14,d14) := by
      simpa only [lowJointValue,N76RightLowPairProjection.lowPairValue,
        q13,r13,r13k,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.add_zero] using e13
    have hc14 : c14=8 := (congrArg Prod.fst pair14).symm
    have hd14 : d14=d13+(d13+k13) := (congrArg Prod.snd pair14).symm
    have d14lo : 10≤d14 := by omega
    have d14hi : d14≤17 := by omega
    have q14 : (d14+k14)/10=1 := by omega
    have ec := e14c
    rw [hc14,q14] at ec
    have hc15 : c15=12 := by
      simpa only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using ec.symm
    have ed : d14%10+9=d15 := by
      simpa only [highPairValue,hc14,q14,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using e14d
    have r14 : d14%10+10=d14 := by omega
    have d15eq : d15+1=d14 := by omega
    have d15lo : 9≤d15 := by omega
    have d15hi : d15≤16 := by omega
    have q15bound : (d15+k15)/10≤1 := by omega
    have first15 := congrArg Prod.fst e15
    change (c15+1)%10+(c15+(d15+k15)/10)%10=b16 at first15
    rw [hc15] at first15
    have q15one : (d15+k15)/10=1 := by
      rcases carry_cases ((d15+k15)/10) q15bound with zero|one
      · have he := first15
        rw [zero] at he
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        exact False.elim (not5 he.symm)
      · exact one
    have hb16 : b16=6 := by
      have he := first15
      rw [q15one] at he
      simpa only [Nat.reduceAdd,Nat.reduceMod] using he.symm
    have second15 := congrArg Prod.snd e15
    change (d15+(c15+1)/10)%10+(d15+k15)%10=c16 at second15
    rw [hc15] at second15
    simp only [Nat.reduceAdd,Nat.reduceDiv] at second15
    have remA : (d15+1)%10+10=d15+1 := by omega
    have remB : (d15+k15)%10+10=d15+k15 := by omega
    have affine : c16+41=4*d12+2*k13+k15 := by omega
    exact Or.inl ⟨by omega,hb16,affine,by intro bad; omega⟩
  · have remaining : d12=14 ∨ d12=15 := by omega
    rcases remaining with fourteen|fifteen
    · have hd13 : d13=9 := by omega
      rw [hd13] at e13
      rcases carry_cases k13 bk13 with rfl|rfl <;>
        rcases carry_cases k14 bk14 with rfl|rfl <;>
        rcases carry_cases k15 bk15 with rfl|rfl
      all_goals
        simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e13
        rcases e13 with ⟨e13c,e13d⟩
        subst c14
        subst d14
        simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e14c e14d
        subst c15
        subst d15
        simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e15
        rcases e15 with ⟨e15b,e15c⟩
        subst b16
        subst c16
        omega
    · have hd13 : d13=10 := by omega
      rw [hd13] at e13
      rcases carry_cases k13 bk13 with rfl|rfl <;>
        rcases carry_cases k14 bk14 with rfl|rfl <;>
        rcases carry_cases k15 bk15 with rfl|rfl
      all_goals
        simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e13
        rcases e13 with ⟨e13c,e13d⟩
        subst c14
        subst d14
        simp only [highPairValue,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at e14c e14d
        subst c15
        subst d15
        simp only [lowJointValue,N76RightLowPairProjection.lowPairValue,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Prod.mk.injEq] at e15
        rcases e15 with ⟨e15b,e15c⟩
        subst b16
        subst c16
        omega

/-- The actual phase12 fourth coefficient fixes a stronger phase16 state.
All K values are exits of the original phase13/15 drop4 suffixes, not
independently selected Boolean ports. Neither surviving branch asserts existence. -/
theorem right228_phase12_prefix204_fourth_phase16_state
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a12 : coeff (R 12) 0=2) (b12 : coeff (R 12) 1=0)
    (c12 : coeff (R 12) 2=4)
    (dlo : 7≤coeff (R 12) 3) (dhi : coeff (R 12) 3≤16) :
    let K := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame t).highIn
    coeff (R 16) 0=6 ∧
    ((10≤coeff (R 12) 3 ∧ coeff (R 12) 3≤14 ∧
        coeff (R 16) 1=6 ∧
        coeff (R 16) 2+41=4*coeff (R 12) 3+2*K 13+K 15 ∧
        (coeff (R 12) 3=14 → K 13=0)) ∨
      (coeff (R 12) 3=15 ∧ coeff (R 16) 1=7 ∧
        coeff (R 16) 2=9 ∧ K 13=0 ∧ K 15=0)) := by
  dsimp only
  have hw3 (p : Fin 228) : 3≤(R p).length :=
    Nat.le_trans (by decide : 3≤4) (hw p)
  have hw2 (p : Fin 228) : 2≤(R p).length :=
    Nat.le_trans (by decide : 2≤4) (hw p)
  have interval := right228_phase12_prefix204_fourth_between_ten_and_fifteen
    R h hw a12 b12 c12 dlo dhi
  obtain ⟨a16,_a17,_a18,_a19,_a20,_a21,_a22,b17lo,_b19lo,_b21hi⟩ :=
    right228_phase12_prefix204_to_phase22_five R h hw3 a12 b12 c12
  have not5 : coeff (R 16) 1≠5 := by
    intro hb
    exact right228_phase16_ne_6_5 R h hw3 ⟨a16,hb⟩
  have not8 : coeff (R 16) 1≠8 := by
    intro hb
    exact right228_phase16_ne_6_8 R h hw3 ⟨a16,hb⟩
  have not699 : ¬ (coeff (R 16) 1=9 ∧ coeff (R 16) 2=9) := by
    intro hc
    exact right228_phase16_prefix699_impossible R h hw3 a16 hc.1 hc.2
  have not10 : coeff (R 16) 1≠10 := by
    intro hb
    have hp17 := right228_high_pair_projection R 0 h (16 : Fin 228) 0
      (by rfl) hw2
    change HighPairAllowed (coeff (R 16) 0) (coeff (R 16) 1)
      (coeff (R 17) 1) at hp17
    rw [a16,hb] at hp17
    have b17 : coeff (R 17) 1=7 := by
      simpa [HighPairAllowed,highPairOutputs,highPairValue] using hp17
    omega
  obtain ⟨bk12,bk13,bk14,bk15,e12,e13,e14c,e14d,e15⟩ :=
    phase12_fourth_equations R h hw a12 b12 c12
  have restriction := surviving_fourth_arithmetic _ _ _ _ _ _ _ _ _ _ _ _
    interval.1 interval.2 bk12 bk13 bk14 bk15 e12 e13 e14c e14d e15
    not5 not8 not699 not10
  refine ⟨a16,?_⟩
  rcases restriction with small|fifteen
  · exact Or.inl ⟨interval.1,small⟩
  · exact Or.inr fifteen

end N76RightPhaseTwelveThirdFourCut
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_ne_6_8
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_prefix6810_impossible
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_prefix68_third_zero_or_one
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase12_prefix204_fourth_between_ten_and_fifteen
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase8_prefix1739_phase12_refined
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_head6_phase17_second14_impossible
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_ne_6_17
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase16_ne_6_5
#print axioms N76RightPhaseTwelveThirdFourCut.right228_phase12_prefix204_fourth_phase16_state
