import P196.UniformCapGluing.RightPhaseThirtyTwoZeroLatch
import P196.UniformCapGluing.RightHighPairProjection
import P196.UniformCapGluing.RightLowJointProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

An actual phase36 prefix [2,2,6,9] cannot have reverse drop-four
exit one at both phases36 and37. The proof uses the complete original
high36 window, its actual source inlet one, the next inlet zero,
the real low-head alternatives [0]/[1] and the target border [2].

A second actual-row adapter excludes phase38 second/third [17,13]
after phase36 prefix [2,2,6]. All suffix carries belong to the same
physical rows. Independent phase widths and empty remaining tails
are retained. The accepted finite-word latch is reused without new
mathematical credit; no full C8 exclusion is asserted.
-/
namespace N76RightPhaseThirtySixPrefix2269
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection N76RightLowJointProjection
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

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem phase36_drop_six (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 1=1) :
    (window (2::2::2::2::6::9::T) 0 1 [L] [2] []).drop 6 =
      window T 0 1 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

private theorem low_eight_thirteen (d e : Nat)
    (hd : d≤18) (he : e≤1) (hk : (d+e)/10=1)
    (ho : N76RightLowPairProjection.lowPairValue 8 d 0 e=13) :
    d=16 ∧ e=1 := by
  simp only [N76RightLowPairProjection.lowPairValue,Nat.add_zero,Nat.reduceDiv]
    at ho
  have hdq : d/10≤1 := by omega
  have cases : d/10=0 ∨ d/10=1 := by omega
  rcases cases with zero|one <;> omega

private theorem high_six_sixteen (d e : Nat)
    (hd : d≤18) (he : e≤1)
    (ho : highPairValue 6 d 0 e=16) :
    d=9 ∧ e=1 := by
  have hb : (d+e)/10≤1 := by omega
  have cases : (d+e)/10=0 ∨ (d+e)/10=1 := by omega
  rcases cases with zero|one
  · simp only [highPairValue,Nat.add_zero,Nat.reduceDiv,zero,
      Nat.reduceAdd,Nat.reduceMod] at ho
    omega
  · simp only [highPairValue,Nat.add_zero,Nat.reduceDiv,one,
      Nat.reduceAdd,Nat.reduceMod] at ho
    omega

/-- The complete actual high36 window excludes the simultaneous
source/target drop-four reverse exits one for prefix [2,2,6,9]. -/
theorem right228_phase36_prefix2269_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=2)
    (c36 : coeff (R 36) 2=6) (d36 : coeff (R 36) 3=9)
    (e36 : exitCarry ((R 36).drop 4).reverse (tableFrame 36).highIn=1)
    (e37 : exitCarry ((R 37).drop 4).reverse (tableFrame 37).highIn=1) :
    False := by
  let T : List Nat := (R 36).drop 4
  let U : List Nat := (R 37).drop 4
  have row36 := split_four (R 36) (hw (36 : Fin 228))
  rw [a36,b36,c36,d36] at row36
  change R 36=2::2::6::9::T at row36
  have row37 :
      R 37=coeff (R 37) 0::coeff (R 37) 1::coeff (R 37) 2::
        coeff (R 37) 3::U :=
    split_four (R 37) (hw (37 : Fin 228))
  have source_exit : exitCarry T.reverse 1=1 := e36
  have target_exit : exitCarry U.reverse 0=1 := e37
  have edge := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge
  rw [row36] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat := if exitCarry (2::2::2::2::6::9::T) 0=0 then 0 else 1
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have window36 :
      window (2::2::2::2::6::9::T) 0 1 [L] [2] [] =
        ([4,4]++R 37)++[2] := by
    have whole := edge.2.2.1
    change window (2::2::2::2::6::9::T) 0 1
      (if exitCarry (2::2::2::2::6::9::T) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::2::6::9::T).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::2::6::9::T) 0=0 then [] else []) =
        []++([4,4]++R 37)++[2] at whole
    by_cases hl : exitCarry (2::2::2::2::6::9::T) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::2::6::9::T).reverse 1=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 6) window36
  change (window (2::2::2::2::6::9::T) 0 1 [L] [2] []).drop 6 =
    (([4,4]++R 37)++[2]).drop 6 at tail
  rw [phase36_drop_six T L source_exit,row37] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
    T 1 L (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

/-- The actual phase36 prefix [2,2,6] cannot reach second/third
[17,13] at phase38. Both adjacent suffix exits are derived from the
original high36 and moving-low37 rows. -/
theorem right228_phase36_prefix226_phase38_1713_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a36 : coeff (R 36) 0=2) (b36 : coeff (R 36) 1=2)
    (c36 : coeff (R 36) 2=6)
    (b38 : coeff (R 38) 1=17) (c38 : coeff (R 38) 2=13) :
    False := by
  let D36 : Nat := coeff (R 36) 3
  let D37 : Nat := coeff (R 37) 3
  let T : List Nat := (R 36).drop 4
  let U : List Nat := (R 37).drop 4
  let E36 : Nat := exitCarry T.reverse 1
  let E37 : Nat := exitCarry U.reverse 0
  let K36 : Nat := exitCarry (D36::T).reverse 1
  let K37 : Nat := exitCarry (D37::U).reverse 0
  have width37 : 4≤(R (37 : Nat)).length := hw (37 : Fin 228)
  have width38 : 4≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have long37 : 5<([4,4]++R (37 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have long38 : 5<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have row36 := split_four (R 36) (hw (36 : Fin 228))
  rw [a36,b36,c36] at row36
  change R 36=2::2::6::D36::T at row36
  have edge36 := h 36 (by decide)
  change Accept (rightFrame (tableFrame 36) 0 2 4)
    ([2,2]++R 36) ([4,4]++R 37) at edge36
  rw [row36] at edge36
  have d36bound : D36≤18 := edge36.1 D36 (by simp)
  have e36bound : E36≤1 := actual_suffix_bound R h (36 : Fin 228) 4
  have k36bound : K36≤1 := by
    have bound : exitCarry ((R (36 : Nat)).drop 3).reverse 1≤1 :=
      actual_suffix_bound R h (36 : Fin 228) 3
    rw [row36] at bound
    simpa only [List.drop_succ_cons,List.drop_zero] using bound
  have q6 : (6+K36)/10=0 := Nat.div_eq_of_lt (by omega)
  have out36 := high_three (tableFrame 36) 2 2 2 6 0 2 4
    (D36::T) (R 37) rfl rfl (by omega) edge36
  change
    highPairValue 2 2 0 ((2+(6+K36)/10)/10)=coeff (R 37) 0 ∧
    highPairValue 2 2 0 ((6+K36)/10)=coeff (R 37) 1 ∧
    highPairValue 2 6 0 K36=coeff (R 37) 2 at out36
  simp only [highPairValue,q6,Nat.add_zero,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod] at out36
  have a37 : coeff (R 37) 0=4 := out36.1.symm
  have b37 : coeff (R 37) 1=4 := out36.2.1.symm
  have c37 : coeff (R 37) 2=8 := out36.2.2.symm
  have row37 := split_four (R 37) width37
  rw [a37,b37,c37] at row37
  change R 37=4::4::8::D37::U at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have d37bound : D37≤18 := edge37.1 D37 (by simp)
  have e37bound : E37≤1 := actual_suffix_bound R h (37 : Fin 228) 4
  have k37bound : K37≤1 := by
    have bound : exitCarry ((R (37 : Nat)).drop 3).reverse 0≤1 :=
      actual_suffix_bound R h (37 : Fin 228) 3
    rw [row37] at bound
    simpa only [List.drop_succ_cons,List.drop_zero] using bound
  have out37 := actual_low_value (tableFrame 37) [4,4,4] (D37::U)
    ([8,8]++R 38) 4 8 0 4 8 2 rfl rfl (by omega) edge37
  have second37 := congrArg Prod.snd out37
  change N76RightLowPairProjection.lowPairValue 4 8 0 K37=
    coeff (R 38) 1 at second37
  rw [b38] at second37
  have small37 : 8+K37<10 := by omega
  simp only [N76RightLowPairProjection.lowPairValue,Nat.add_zero,
    Nat.reduceDiv,Nat.reduceMod,Nat.mod_eq_of_lt small37] at second37
  have one37 : K37=1 := by omega
  have thirdOut := actual_low_value (tableFrame 37) [4,4,4,4] U
    ([8,8]++R 38) 8 D37 0 4 8 3 rfl rfl (by omega) edge37
  have third37 := congrArg Prod.snd thirdOut
  change N76RightLowPairProjection.lowPairValue 8 D37 0 E37=
    coeff (R 38) 2 at third37
  rw [c38] at third37
  have q37 : (D37+E37)/10=1 := (reverse_exit D37 U 0).symm.trans one37
  have d37facts := low_eight_thirteen D37 E37 d37bound e37bound q37 third37
  have fourth36 := actual_high_value (tableFrame 36) [2,2,2,2] T
    ([4,4]++R 37) 6 D36 0 2 4 5 rfl rfl long37 edge36
  change highPairValue 6 D36 0 E36=D37 at fourth36
  rw [d37facts.1] at fourth36
  have d36facts := high_six_sixteen D36 E36 d36bound e36bound fourth36
  exact right228_phase36_prefix2269_no_double_one R h hw
    a36 b36 c36 d36facts.1 d36facts.2 d37facts.2

end N76RightPhaseThirtySixPrefix2269
#print axioms N76RightPhaseThirtySixPrefix2269.right228_phase36_prefix2269_no_double_one
#print axioms N76RightPhaseThirtySixPrefix2269.right228_phase36_prefix226_phase38_1713_impossible
