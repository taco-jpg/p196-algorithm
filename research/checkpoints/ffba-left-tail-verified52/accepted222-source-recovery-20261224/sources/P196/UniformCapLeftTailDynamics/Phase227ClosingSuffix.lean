import P196.UniformCapLeftTailDynamics.AlternativeClosingWitness
import P196.UniformCapLeftTailDynamics.Phase0ThirdTail

/-! A necessary closing suffix for the standalone uniform-six LEFT cap.
The two actual edges are 227-to-zero and zero-to-one at rotation zero.
Every prefix is arbitrary, both physical guards remain premises of Accept,
and the complete middle cap is shared. Source bounds and the minimum width
come from those actual premises. This file supplies no original First228
adapter or returning-cap construction. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The six reversed closing outputs retain the four actual target-cap
coefficients. Their scalar uniqueness uses the existing inverse-cell proof;
the inlet is the exit of the complete preceding source prefix. -/
theorem phase227_closing_suffix_unique (P Z : List Nat) (w z x : Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[w,z,x,10,10]) (Z++[0,6,6,2,2,2])) :
    w=9 ∧ z=12 ∧ x=12 ∧ exitCarry P (tableFrame 75).lowIn=1 := by
  have hl : (tableFrame 75).lowIn=1 := rfl
  have hH0 : (tableFrame 75).highLeft0=[] := rfl
  have hH1 : (tableFrame 75).highLeft1=[] := rfl
  have hR : (tableFrame 75).highRight0.length=1 := rfl
  have hTR : (tableFrame 75).targetRight=[] := rfl
  have hp : ∀ y∈P,y≤18 := by
    intro y hy
    exact h.1 y (List.mem_append_left _ hy)
  have hwB : w≤18 := h.1 w (by simp)
  have hzB : z≤18 := h.1 z (by simp)
  have hxB : x≤18 := h.1 x (by simp)
  let a := exitCarry P 1
  let b := (w+a)/10
  let c := (z+b)/10
  let e := (x+c)/10
  have ha : a≤1 := exit_bound P 1 (by decide) hp
  have hb : b≤1 := by dsimp [b]; omega
  have hc : c≤1 := by dsimp [c]; omega
  have he : e≤1 := by dsimp [e]; omega
  have hreset : (10+e)/10=1 := by omega
  have hlo : (digits (P++[w,z,x,10,10]) 1).reverse =
      1::((10+e)%10)::((x+c)%10)::((z+b)%10)::((w+a)%10)::
        (digits P 1).reverse := by
    rw [digits_append]
    change (digits P 1 ++ [(w+a)%10,(z+b)%10,(x+c)%10,
      (10+e)%10,(10+(10+e)/10)%10]).reverse = _
    rw [hreset]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_nil]
  have hhi : digits (P++[w,z,x,10,10]).reverse 1 =
      1::1::((x+1)%10)::((z+(x+1)/10)%10)::
        ((w+(z+(x+1)/10)/10)%10)::
        digits P.reverse ((w+(z+(x+1)/10)/10)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[w,z,x,10,10]) 1 1 [1] [] [1] =
      (tableFrame 75).targetLeft ++ (Z++[0,6,6,2,2,2]) := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.append_nil] using h.2.2.1
  have hh := congrArg (fun A : List Nat => A.reverse.take 6) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  have hlast : (10+e)%10+1=2 := by omega
  have hxout : (x+c)%10+(x+1)%10=6 := by omega
  have hzout : (z+b)%10+(z+(x+1)/10)%10=6 := by omega
  have hwout : (w+a)%10+(w+(z+(x+1)/10)/10)%10=0 := by omega
  have hu := alternative_closing_scalar_unique w z x a hwB hzB hxB ha
    hlast hxout hzout hwout
  simpa only [Prod.mk.injEq,a,hl] using hu

private theorem suffix_three_of_length (L : List Nat) (h : 3≤L.length) :
    ∃ P w z x, L=P++[w,z,x] := by
  have hr : 3≤L.reverse.length := by simpa only [List.length_reverse] using h
  cases he : L.reverse with
  | nil => simp [he] at hr
  | cons x xs =>
    cases xs with
    | nil => simp [he] at hr
    | cons z zs =>
      cases zs with
      | nil => simp [he] at hr
      | cons w ws =>
        refine ⟨ws.reverse,w,z,x,?_⟩
        have hh := congrArg List.reverse he
        simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
          List.singleton_append,List.cons_append,List.nil_append] using hh

/-- Two actual full steps force the closing suffix and its preceding carry.
No separate width or coefficient-bound hypothesis is needed: the opening
excludes width three, and actual step width supplies the source suffix. -/
theorem closing_opening_suffix_necessary (L Q R : List Nat)
    (h227 : leftCapStep 227 0 L (Q++[6,6,2]))
    (h0 : leftCapStep 0 0 (Q++[6,6,2]) (R++[6,12,8])) :
    ∃ P T, L=P++[9,12,12] ∧ Q=T++[0] ∧ P≠[] ∧
      exitCarry P (tableFrame 75).lowIn=1 := by
  have hwidth := left_cap_step_width 227 0 L (Q++[6,6,2]) h227
  have h227A : Accept (leftFrame (tableFrame 75) 1 1 2)
      (L++[10,10]) (Q++[6,6,2,2,2]) := by
    change Accept (leftFrame (tableFrame 75) 1 1 2)
      (L++[10,10]) ((Q++[6,6,2])++[2,2]) at h227
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227
  have h0A : Accept (leftFrame (tableFrame 0) 0 2 4)
      (Q++[6,6,2,2,2]) (R++[6,12,8,4,4]) := by
    change Accept (leftFrame (tableFrame 0) 0 2 4)
      ((Q++[6,6,2])++[2,2]) ((R++[6,12,8])++[4,4]) at h0
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0
  have hn : Q≠[] := phase0_source_prefix_ne_nil Q R h0A
  have hQlen : 1≤Q.length := by
    cases Q with
    | nil => exact False.elim (hn rfl)
    | cons q qs => simp
  simp only [List.length_append,List.length_cons,List.length_nil] at hwidth
  have hL : 4≤L.length := by omega
  obtain ⟨P,w,z,x,hsource⟩ := suffix_three_of_length L (by omega)
  have hP : P≠[] := by
    intro hnil
    simp [hsource,hnil] at hL
  have hconcat := List.dropLast_concat_getLast hn
  have hroot : Q=Q.dropLast++[Q.getLastD 0] := by
    simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast hn,
      Option.getD_some] using hconcat.symm
  rw [hroot] at h227A h0A
  have hzero := phase0_fourth_zero Q.dropLast R (Q.getLastD 0) (by
    simpa only [List.append_assoc,List.singleton_append] using h0A)
  rw [hsource] at h227A
  have hu := phase227_closing_suffix_unique P Q.dropLast w z x (by
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,
      List.nil_append,hzero] using h227A)
  obtain ⟨hw,hz,hx,ha⟩ := hu
  refine ⟨P,Q.dropLast,?_,?_,hP,ha⟩
  · simpa only [hw,hz,hx] using hsource
  · simpa only [hzero] using hroot

/-- The standalone returning-cap interface keeps the genuine 227-to-zero
edge and zero-to-one edge, with all remaining rows arbitrary. -/
theorem returning_left_closing_suffix_necessary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 P1 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=P1++[6,12,8]) :
    ∃ P T, Q 227=P++[9,12,12] ∧ Q 0=T++[0,6,6,2] ∧ P≠[] ∧
      exitCarry P (tableFrame 75).lowIn=1 := by
  have h227 := h 227 (by decide)
  have h0 := h 0 (by decide)
  change leftCapStep 227 0 (Q 227) (Q 0) at h227
  change leftCapStep 0 0 (Q 0) (Q 1) at h0
  rw [hs0] at h227
  rw [hs0,hs1] at h0
  obtain ⟨P,T,hsource,hroot,hP,ha⟩ :=
    closing_opening_suffix_necessary (Q 227) P0 P1 h227 h0
  refine ⟨P,T,hsource,?_,hP,ha⟩
  rw [hs0,hroot]
  simp only [List.append_assoc,List.singleton_append]

#print axioms phase227_closing_suffix_unique
#print axioms closing_opening_suffix_necessary
#print axioms returning_left_closing_suffix_necessary

/-- The physical phase-75 prefix guard fixes the reverse exit of the same
preceding prefix. The displayed closing suffix carries inlet one through
all five reversed cells, so no independent high carry is introduced. -/
theorem phase227_closing_prefix_high_exit (P Z : List Nat)
    (h : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[9,12,12,10,10]) Z) : exitCarry P.reverse 1=0 := by
  have hrev : exitCarry (P++[9,12,12,10,10]).reverse 1 =
      exitCarry P.reverse 1 := by
    rw [List.reverse_append,exit_append] <;> rfl
  have hfalse : (tableFrame 75).prefix1=false := rfl
  have hg := h.2.1
  change (if exitCarry (P++[9,12,12,10,10]).reverse 1=0 then
    (tableFrame 75).prefix0 else (tableFrame 75).prefix1)=true at hg
  rw [hrev] at hg
  by_cases hz : exitCarry P.reverse 1=0
  · exact hz
  · rw [if_neg hz,hfalse] at hg
    cases hg

/-- The closing suffix and both normalization exits concern one actual
preceding prefix. Physical low inlet one gives exit one; the full physical
high guard gives reverse exit zero from the reset inlet one. -/
theorem returning_left_closing_prefix_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 P1 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=P1++[6,12,8]) :
    ∃ P T, Q 227=P++[9,12,12] ∧ Q 0=T++[0,6,6,2] ∧ P≠[] ∧
      exitCarry P 1=1 ∧ exitCarry P.reverse 1=0 := by
  obtain ⟨P,T,hsource,hroot,hP,hlo⟩ :=
    returning_left_closing_suffix_necessary Q h P0 P1 hs0 hs1
  have h227 := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  rw [hsource] at h227
  have hhi := phase227_closing_prefix_high_exit P (Q 0++[2,2]) (by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227)
  have hl : (tableFrame 75).lowIn=1 := rfl
  refine ⟨P,T,hsource,hroot,hP,?_,hhi⟩
  simpa only [hl] using hlo

#print axioms phase227_closing_prefix_high_exit
#print axioms returning_left_closing_prefix_ports
end UniformCapLeftTailDynamics
