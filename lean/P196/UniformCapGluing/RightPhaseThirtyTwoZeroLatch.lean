import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapGluing.RightInteriorCoherence
import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED.

The finite dual-nine latch is extended to either actual binary inlet and
a boundary digit at most nine. The induction follows the published
OddStrict argument; its earlier inlet-one/boundary-at-most-one theorem
does not directly cover the zero-inlet edge used here.

The physical endpoint excludes simultaneous actual drop-three reverse
exits one at phases32 and33 when phase32 begins [17,3,9]. It retains the
original Right228 interface, rotation zero, independent phase widths,
the real high inlet zero at both phases and the actual target border5.
It does not exclude the full phase30-third14 branch or assert a cap.
-/
namespace N76RightPhaseThirtyTwoZeroLatch
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/- Adapted from OddStrict.odd_maximal_window_bound; the bound on L is9. -/
private theorem small_boundary_window_bound (A : List Nat) (l i L b : Nat)
    (hL : L≤9) (hb : b≤9) :
    ∀ x ∈ window A l i [L] [b] [], x≤18 := by
  induction A generalizing l b with
  | nil =>
    intro x hx
    have hx' : x=L+b := by simpa [window,digits] using hx
    omega
  | cons q A ih =>
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons]
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have hm : (q+l)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · apply ih ((q+l)/10) ((q+exitCarry A.reverse i)%10) ?_ x hx
      have hm : (q+exitCarry A.reverse i)%10<10 := Nat.mod_lt _ (by decide)
      omega

/-- Two actual reverse exits one cannot persist through this finite
shifted window. Both binary source inlets and all one-digit boundaries
are included; the target reverse inlet is exactly zero. -/
theorem small_boundary_dual_nine_latch_impossible (A : List Nat) :
    ∀ i L : Nat, i≤1 → L≤9 → (∀ q ∈ A,q≤18) →
      exitCarry A.reverse i=1 →
      exitCarry (window A 0 i [L] [0] []).reverse 0=1 → False := by
  induction A with
  | nil =>
    intro i L hi hL hA ha hz
    simp [window,digits,exitCarry] at hz
    omega
  | cons q A ih =>
    intro i L hi hL hA ha hz
    have hqbound : q≤18 := hA q (by simp)
    have hAbound : ∀ a ∈ A,a≤18 := fun a ha => hA a (by simp [ha])
    have hkbound : exitCarry A.reverse i≤1 :=
      exit_bound _ i hi (by simpa using hAbound)
    have hwindow := small_boundary_window_bound A (q/10) i L
      ((q+exitCarry A.reverse i)%10) hL (by
        have hm : (q+exitCarry A.reverse i)%10<10 := Nat.mod_lt _ (by decide)
        omega)
    have hout := exit_bound
      (window A (q/10) i [L] [(q+exitCarry A.reverse i)%10] []).reverse 0
      (by decide) (by simpa using hwindow)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at ha
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.TerminalPrefixProduct.high_cons] at hz
    simp only [Nat.add_zero] at hz
    have hq : q=9 := by omega
    have hk : exitCarry A.reverse i=1 := by omega
    subst q
    have ht : exitCarry (window A 0 i [L] [0] []).reverse 0=1 := by
      simp only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hz hout
      omega
    exact ih i L hi hL hAbound hk ht

/- Exact existing three-cell list split; zero new mathematical credit. -/
private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

private theorem phase32_drop_five (T : List Nat) (L : Nat)
    (hk : exitCarry T.reverse 0=1) :
    (window (8::8::17::3::9::T) 0 0 [L] [8] []).drop 5 =
      window T 0 0 [L] [0] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hk]

/-- An actual phase32 prefix [17,3,9] cannot have reverse drop-three
carry one on both sides of the original edge32. The two inlets remain
the actual table inlets; neither is a freely chosen exterior port. -/
theorem right228_phase32_prefix1739_no_double_one
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a32 : coeff (R 32) 0=17) (b32 : coeff (R 32) 1=3)
    (c32 : coeff (R 32) 2=9)
    (k32 : exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=1)
    (k33 : exitCarry ((R 33).drop 3).reverse (tableFrame 33).highIn=1) :
    False := by
  let T : List Nat := (R 32).drop 3
  let U : List Nat := (R 33).drop 3
  have row32 := split_three (R 32) (hw (32 : Fin 228))
  rw [a32,b32,c32] at row32
  change R 32=17::3::9::T at row32
  have row33 : R 33=coeff (R 33) 0::coeff (R 33) 1::coeff (R 33) 2::U :=
    split_three (R 33) (hw (33 : Fin 228))
  have source_exit : exitCarry T.reverse 0=1 := k32
  have target_exit : exitCarry U.reverse 0=1 := k33
  have edge := h 32 (by decide)
  change Accept (rightFrame (tableFrame 32) 0 8 16)
    ([8,8]++R 32) ([16,16]++R 33) at edge
  rw [row32] at edge
  have boundedT : ∀ q ∈ T,q≤18 := by
    intro q hq
    exact edge.1 q (by simp [hq])
  let L : Nat := if exitCarry (8::8::17::3::9::T) 0=0 then 4 else 5
  have hL : L≤9 := by dsimp [L]; split <;> omega
  have window32 :
      window (8::8::17::3::9::T) 0 0 [L] [8] [] =
        ([16,16]++R 33)++[5] := by
    have whole := edge.2.2.1
    change window (8::8::17::3::9::T) 0 0
      (if exitCarry (8::8::17::3::9::T) 0=0 then [4] else [5])
      (if exitCarry (8::8::17::3::9::T).reverse 0=0 then [8] else [8])
      (if exitCarry (8::8::17::3::9::T) 0=0 then [] else []) =
        []++([16,16]++R 33)++[5] at whole
    by_cases hl : exitCarry (8::8::17::3::9::T) 0=0 <;>
      by_cases hg : exitCarry (8::8::17::3::9::T).reverse 0=0
    all_goals simpa only [L,hl,hg,if_pos,if_neg,List.nil_append] using whole
  have tail := congrArg (fun W : List Nat => W.drop 5) window32
  change (window (8::8::17::3::9::T) 0 0 [L] [8] []).drop 5 =
    (([16,16]++R 33)++[5]).drop 5 at tail
  rw [phase32_drop_five T L source_exit,row33] at tail
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    at tail
  apply small_boundary_dual_nine_latch_impossible T 0 L
    (by decide) hL boundedT source_exit
  rw [tail]
  simpa [List.reverse_append,exit_append,exitCarry] using target_exit

end N76RightPhaseThirtyTwoZeroLatch
#print axioms N76RightPhaseThirtyTwoZeroLatch.small_boundary_dual_nine_latch_impossible
#print axioms N76RightPhaseThirtyTwoZeroLatch.right228_phase32_prefix1739_no_double_one
