import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackward

/-! The actual closing edge bounds the root-eight fifth coefficient.
The real226-to227 fourth update and original227-to0 fifth output share
their true source prefixes. No forward cap search or changed return. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The complete closing window exposes its fifth output. The physical
target-left thirteen and both collars remain in the equality. -/
theorem phase227_eight_fifth_output (P R : List Nat) (m n : Nat)
    (hin : (m+exitCarry P 1)/10=1)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[m,9,13,12,10,10]) ((R++[n,0,8,6,2])++[2,2])) :
    n=(m+exitCarry P 1)%10+(m+1)%10 := by
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTL : (tableFrame 75).targetLeft=[13] := rfl
  have hTR : (tableFrame 75).targetRight.length=0 := rfl
  have hlo : digits (P++[m,9,13,12,10,10]) 1 =
      digits P 1++[(m+exitCarry P 1)%10,0,4,3,1,1] := by
    simp [digits_append,digits,hin]
  have hhi : (digits (P++[m,9,13,12,10,10]).reverse 1).reverse =
      (digits P.reverse ((m+1)/10)).reverse++[(m+1)%10,0,4,3,1,1] := by
    simp [List.reverse_append,digits]
  have hw : window (P++[m,9,13,12,10,10]) 1 1 [1] [] [1] =
      [13]++R++[n,0,8,6,2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.append_assoc,
      List.cons_append,List.nil_append,List.append_nil] using h.2.2.1
  let B := List.zipWith (·+·) (digits P 1)
    (digits P.reverse ((m+1)/10)).reverse
  have hlen : (digits P 1).length =
      (digits P.reverse ((m+1)/10)).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [(m+exitCarry P 1)%10,0,4,3,1,1,1])
    (l₂' := [(m+1)%10,0,4,3,1,1,1]) hlen
  have hraw : window (P++[m,9,13,12,10,10]) 1 1 [1] [] [1] =
      B++[(m+exitCarry P 1)%10+(m+1)%10,0,8,6,2,2,2] := by
    unfold window
    rw [hlo,hhi]
    simpa only [B,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,
      Nat.reduceAdd] using hj
  have he : (B++[(m+exitCarry P 1)%10+(m+1)%10])++[0,8,6,2,2,2] =
      (([13]++R)++[n])++[0,8,6,2,2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  have hlast := congrArg (fun A : List Nat => A.reverse.headD 0)
    (List.append_cancel_right he)
  simpa using hlast.symm

private theorem fourth_small_digit_bound (v b q : Nat)
    (hv : v=3 ∨ v=12) (hb : b≤1) (hq : q≤9) :
    (v+b)%10+q≤13 := by
  rcases hv with rfl|rfl <;> omega

private theorem closing_fifth_digit_bound (m a : Nat)
    (hm : m≤13) (ha : a≤1) (hin : (m+a)/10=1) :
    (m+a)%10+(m+1)%10≤8 := by
  by_cases he : m=9
  · subst m
    omega
  · have hm10 : 10≤m := by omega
    have hlow : (m+a)%10=m+a-10 := by omega
    have hhigh : (m+1)%10=m-9 := by omega
    rw [hlow,hhigh]
    omega

/-- The actual row226 fourth3/12 bound limits the following fourth cell.
The normalized high digit is bounded directly, with no independent inlet. -/
theorem returning_left_root_eight_closing_fourth_le_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail3 (Q 227)≤13 := by
  have hwidth := (returning_left_root_eight_shape Q h P0 hroot).1
  have hpre := returning_left_root_eight_preclosing_data Q h P0 hroot
  let n := tail4 (Q 226)
  let v := tail3 (Q 226)
  let w := tail2 (Q 226)
  let z := tail1 (Q 226)
  let x := tail0 (Q 226)
  let a := exitCarry (prefix5 (Q 226)) (tableFrame 74).lowIn
  let b := (n+a)/10
  let q := (n+(v+(w+(z+(x+1)/10)/10)/10)/10)%10
  have hf := returning_four_tail 0 Q h hwidth 226 (by decide)
  change FourTailStep true false 14 n v w z x a
    (tail3 (Q 227)) (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hf
  have hn : n≤18 := hf.1
  have ha : a≤1 := hf.2.1
  have hb : b≤1 := by
    dsimp only [b]
    omega
  have hq : q≤9 := by
    have hlt : q<10 := Nat.mod_lt _ (by decide)
    omega
  have hv : v=3 ∨ v=12 := hpre.2.2.2.1
  have hout : tail3 (Q 227)=(v+b)%10+q := hf.2.2.2.2
  rw [hout]
  exact fourth_small_digit_bound v b q hv hb hq

/-- Every actual root-eight return has fifth coefficient at most eight.
The real227-to0 edge and its same preceding-prefix inlet are retained. -/
theorem returning_left_root_eight_fifth_le_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    tail4 (Q 0)≤8 := by
  have hshape := returning_left_root_eight_shape Q h P0 hroot
  have hwidth := hshape.1
  obtain ⟨A,B,hA,hrow0,hrow1⟩ := hshape.2
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    exact hwidth
  have ht0 := opening_append_tails P0 8 6 2
  have hw0 : tail2 (Q 0)=8 := by rw [hroot]; exact ht0.2.1
  have hz0 : tail1 (Q 0)=6 := by rw [hroot]; exact ht0.2.2.1
  have hx0 : tail0 (Q 0)=2 := by rw [hroot]; exact ht0.2.2.2
  have hv0 : tail3 (Q 0)=0 := by
    rw [hrow0]
    simp [tail3,prefix3,List.dropLast_append_cons]
  have hs0 := split_five (Q 0) hwidth
  rw [hv0,hw0,hz0,hx0] at hs0
  have hd := returning_left_root_eight_closing_data Q h P0 hroot
  have hs227 := split_four (Q 227) (by omega)
  rw [hd.1,hd.2.1,hd.2.2.1] at hs227
  have hin := hd.2.2.2
  change exitCarry (prefix3 (Q 227)) 1=1 at hin
  have he := prefix3_exit (Q 227) (by omega) 1
  rw [hin] at he
  have hin' : (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)/10=1 :=
    he.symm
  have h227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  rw [hs227,hs0] at h227
  have hP : ∀ y∈prefix4 (Q 227), y≤18 := by
    intro y hy
    exact h227.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have ha : exitCarry (prefix4 (Q 227)) 1≤1 :=
    exit_bound _ 1 (by decide) hP
  have hm := returning_left_root_eight_closing_fourth_le_thirteen Q h P0 hroot
  have hn := phase227_eight_fifth_output
    (prefix4 (Q 227)) (prefix5 (Q 0)) (tail3 (Q 227)) (tail4 (Q 0)) hin'
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227)
  rw [hn]
  exact closing_fifth_digit_bound _ _ hm ha hin'

#print axioms phase227_eight_fifth_output
#print axioms returning_left_root_eight_closing_fourth_le_thirteen
#print axioms returning_left_root_eight_fifth_le_eight
end UniformCapLeftTailDynamics
