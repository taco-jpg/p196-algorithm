import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.N152CarrySeparation.NeutralEvenBarrier
import P196.UniformCapGluing.RightHighPairProjection

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

The finite shifted-nine zero-exit lemma is an exact retained private
support copy, with no repeated mathematical credit. The new physical
edge54 application uses original high inlet1, target high inlet0,
target border2, and the actual fifth-position source/target tails.
It forces G55=1 when actual54 starts [2,6,14,18] and actual F55=8.
Independent widths allow empty finite tails. No full F9 exclusion.
-/
namespace N76RightPhaseFiftyFourPrefix261418NineLatch
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
open N76RightHighPairProjection N76RightSpatialFifthCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Exact existing supports; zero repeated mathematical credit. -/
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

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem zero_reverse_one_shifted_nine_impossible
    (A : List Nat) (L : Nat) :
    exitCarry A.reverse 1=0 →
    exitCarry (window A 1 1 [L] [9] []).reverse 0=0 → False := by
  induction A with
  | nil =>
    intro source_zero _target_zero
    simp [exitCarry] at source_zero
  | cons q A ih =>
    intro source_zero target_zero
    rw [reverse_exit] at source_zero
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,reverse_exit] at target_zero
    have qnine : q=9 := by omega
    have shorter_source_zero : exitCarry A.reverse 1=0 := by omega
    subst q
    have shorter_target_zero :
        exitCarry (window A 1 1 [L] [9] []).reverse 0=0 := by
      simp only [shorter_source_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        at target_zero
      omega
    exact ih shorter_source_zero shorter_target_zero

private theorem phase54_drop_seven (T : List Nat) (L : Nat)
    (hg : exitCarry T.reverse 1=0) :
    (window (2::2::2::6::14::18::9::T) 0 1 [L] [2] []).drop 7 =
      window T 1 1 [L] [9] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hg]

/-- The original phase54 prefix [2,6,14,18,9] cannot have actual
drop-five reverse exit zero on both sides of its high transition. -/
theorem right228_phase54_prefix2614189_no_double_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=14) (d54 : coeff (R 54) 3=18)
    (f54 : coeff (R 54) 4=9)
    (g54 : exitCarry ((R 54).drop 5).reverse (tableFrame 54).highIn=0)
    (g55 : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=0) :
    False := by
  let T : List Nat := (R 54).drop 5
  let U : List Nat := (R 55).drop 5
  have row54 := split_five (R 54) (hw (54 : Fin 228))
  rw [a54,b54,c54,d54,f54] at row54
  change R 54=2::6::14::18::9::T at row54
  have row55 :
      R 55=coeff (R 55) 0::coeff (R 55) 1::coeff (R 55) 2::
        coeff (R 55) 3::coeff (R 55) 4::U :=
    split_five (R 55) (hw (55 : Fin 228))
  have source_exit : exitCarry T.reverse 1=0 := g54
  have target_exit : exitCarry U.reverse 0=0 := g55
  have edge := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge
  rw [row54] at edge
  let L : Nat :=
    if exitCarry (2::2::2::6::14::18::9::T) 0=0 then 0 else 1
  have window54 :
      window (2::2::2::6::14::18::9::T) 0 1 [L] [2] [] =
        ([4,4]++R 55)++[2] := by
    have whole := edge.2.2.1
    change window (2::2::2::6::14::18::9::T) 0 1
      (if exitCarry (2::2::2::6::14::18::9::T) 0=0 then [0] else [1])
      (if exitCarry (2::2::2::6::14::18::9::T).reverse 1=0 then [2] else [2])
      (if exitCarry (2::2::2::6::14::18::9::T) 0=0 then [] else []) =
        []++([4,4]++R 55)++[2] at whole
    by_cases hl : exitCarry (2::2::2::6::14::18::9::T) 0=0 <;>
      by_cases hg : exitCarry (2::2::2::6::14::18::9::T).reverse 1=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 7) window54
  change (window (2::2::2::6::14::18::9::T) 0 1 [L] [2] []).drop 7 =
    (([4,4]++R 55)++[2]).drop 7 at tail
  rw [phase54_drop_seven T L source_exit,row55] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply zero_reverse_one_shifted_nine_impossible T L source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

private theorem high54_fifth_eight_preimage (f g : Nat)
    (hf : f≤18) (hg : g≤1) (he : highPairValue 18 f 1 g=8) :
    f=9 ∧ g=0 := by
  have hq : (f+g)/10=0 ∨ (f+g)/10=1 := by omega
  unfold highPairValue at he
  rcases hq with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he <;> omega

/-- An actual fifth coefficient8 at phase55 forces the unique source
fifth9 with G54=0 and the actual next reverse suffix carry G55=1. -/
theorem right228_phase54_prefix261418_fifth55_eight_carry
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,5≤(R p).length)
    (a54 : coeff (R 54) 0=2) (b54 : coeff (R 54) 1=6)
    (c54 : coeff (R 54) 2=14) (d54 : coeff (R 54) 3=18)
    (f55 : coeff (R 55) 4=8) :
    coeff (R 54) 4=9 ∧
    exitCarry ((R 54).drop 5).reverse (tableFrame 54).highIn=0 ∧
    exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=1 := by
  let T : List Nat := (R 54).drop 5
  have row54 := split_five (R 54) (hw (54 : Fin 228))
  rw [a54,b54,c54,d54] at row54
  change R 54=2::6::14::18::coeff (R 54) 4::T at row54
  have edge := h 54 (by decide)
  change Accept (rightFrame (tableFrame 54) 0 2 4)
    ([2,2]++R 54) ([4,4]++R 55) at edge
  rw [row54] at edge
  have f54b : coeff (R 54) 4≤18 := edge.1 _ (by simp)
  have g54b : exitCarry ((R 54).drop 5).reverse (tableFrame 54).highIn≤1 :=
    actual_suffix_bound R h (54 : Fin 228) 5
  have g55b : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn≤1 :=
    actual_suffix_bound R h (55 : Fin 228) 5
  have fifth55 := actual_high_value (tableFrame 54) [2,2,2,6,14] T
    ([4,4]++R 55) 18 (coeff (R 54) 4) 0 2 4 6 rfl rfl
    (padded_five_bound 4 (R 55) (hw (55 : Fin 228))) edge
  change highPairValue 18 (coeff (R 54) 4) 1
    (exitCarry ((R 54).drop 5).reverse (tableFrame 54).highIn)=coeff (R 55) 4
    at fifth55
  rw [f55] at fifth55
  obtain ⟨f54,g54⟩ := high54_fifth_eight_preimage _ _ f54b g54b fifth55
  have g55 : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=1 := by
    apply Classical.byContradiction
    intro hn
    have hz : exitCarry ((R 55).drop 5).reverse (tableFrame 55).highIn=0 := by omega
    exact right228_phase54_prefix2614189_no_double_zero
      R h hw a54 b54 c54 d54 f54 g54 hz
  exact ⟨f54,g54,g55⟩

end N76RightPhaseFiftyFourPrefix261418NineLatch
#print axioms N76RightPhaseFiftyFourPrefix261418NineLatch.right228_phase54_prefix2614189_no_double_zero
#print axioms N76RightPhaseFiftyFourPrefix261418NineLatch.right228_phase54_prefix261418_fifth55_eight_carry
