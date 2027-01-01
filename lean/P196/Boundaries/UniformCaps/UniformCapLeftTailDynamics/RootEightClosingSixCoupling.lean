import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingFifth
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges

/-! Same-family whole-prefix coupling for the root fifth-six/sixth-twelve
branch. The original closing and opening edges share the displayed root
prefix; no independent replacement returning cap is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem remove_closing_thirteen (T P : List Nat)
    (hT : bounded T) (hl : exitCarry T 1=1)
    (hh : exitCarry T.reverse 1=0)
    (he : aligned T 1 1=[13]++P) :
    ∃ S, T=6::S ∧ bounded S ∧ exitCarry S 0=1 ∧
      exitCarry S.reverse 1=0 ∧ P=aligned S 0 1 := by
  cases T with
  | nil =>
    change (1 : Nat)=0 at hh
    omega
  | cons a S =>
    have ha : a≤18 := hT a (by simp)
    have hS : bounded S := by
      intro y hy
      exact hT y (by simp [hy])
    have hc : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide) (by simpa [bounded] using hS)
    have hout : (a+exitCarry S.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hh
    have hhead : (a+1)%10+(a+exitCarry S.reverse 1)%10=13 := by
      have hx := congrArg (fun A : List Nat => A.headD 0) he
      simpa only [aligned_cons,List.singleton_append,List.headD_cons] using hx
    have hi := nonnine_cell_unique a 6 1 (exitCarry S.reverse 1) 0
      ha (by decide) (by decide) hc (by decide)
      hout hhead
      (by rw [hhead]; decide)
    rcases hi with ⟨rfl,hzero⟩
    refine ⟨S,rfl,hS,?_,hzero,?_⟩
    · change exitCarry S 0=1 at hl
      exact hl
    · rw [aligned_cons,hzero] at he
      change (13::aligned S 0 1)=13::P at he
      exact (List.cons.inj he).2.symm

/-- Exact closing/opening prefix coupling. The same physical root prefix
is an aligned image of a bounded word with true ports(1,0), then enters
the opening map with high inlet1 and the original selected pad3/4. -/
theorem returning_left_root_eight_fifth_six_twelve_prefix_coupling
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2]) :
    ∃ S, Q 227=(6::S)++[15,12,9,13,12] ∧
      bounded S ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧
      P0=aligned S 0 1 ∧
      Q 1=openingPrefix P0++[9,6,8,14,8] ∧
      bounded P0 ∧ bounded (openingPrefix P0) := by
  have hroot8 : Q 0=(P0++[12,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hwidth : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    omega
  have hd := returning_left_root_eight_closing_data Q h (P0++[12,6,0]) hroot8
  have hs227four := split_four (Q 227) (by omega)
  rw [hd.1,hd.2.1,hd.2.2.1] at hs227four
  have hin3 := hd.2.2.2
  change exitCarry (prefix3 (Q 227)) 1=1 at hin3
  have he4 := prefix3_exit (Q 227) (by omega) 1
  rw [hin3] at he4
  have hin4 :
      (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)/10=1 := he4.symm
  have h227four := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227four
  rw [hs227four,hroot] at h227four
  have hP4 : bounded (prefix4 (Q 227)) := by
    intro y hy
    exact h227four.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have ha4 : exitCarry (prefix4 (Q 227)) 1≤1 :=
    exit_bound _ 1 (by decide) hP4
  have hm : tail3 (Q 227)≤18 := h227four.1 _ (by simp)
  have hraw4 := phase227_eight_fifth_output
    (prefix4 (Q 227)) (P0++[12]) (tail3 (Q 227)) 6 hin4
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227four)
  have heq4 : (tail3 (Q 227)+1)%10+
      (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)%10=6 :=
    (Nat.add_comm _ _).trans hraw4.symm
  have hm12 := nonnine_cell_unique (tail3 (Q 227)) 12 1
    (exitCarry (prefix4 (Q 227)) 1) 1 hm (by decide) (by decide) ha4 (by decide)
    hin4 heq4
    (by rw [heq4]; decide)
  have hs227 := split_five (Q 227) hw227
  rw [hm12.1,hd.1,hd.2.1,hd.2.2.1] at hs227
  have he5 := prefix4_exit (Q 227) hw227 1
  rw [hm12.2] at he5
  have hin5 :
      (tail4 (Q 227)+exitCarry (prefix5 (Q 227)) 1)/10=1 := he5.symm
  have h227five := h 227 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227five
  rw [hs227,hroot] at h227five
  have hP5 : bounded (prefix5 (Q 227)) := by
    intro y hy
    exact h227five.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have ha5 : exitCarry (prefix5 (Q 227)) 1≤1 :=
    exit_bound _ 1 (by decide) hP5
  have hsbound : tail4 (Q 227)≤18 := h227five.1 _ (by simp)
  have hraw5 := phase227_twelve_prefix
    (prefix5 (Q 227)) P0 (tail4 (Q 227)) 12 hin5
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227five)
  have hlast := congrArg (fun A : List Nat => A.reverse.headD 0) hraw5.1
  have hsum5 : (tail4 (Q 227)+exitCarry (prefix5 (Q 227)) 1)%10+
      (tail4 (Q 227)+1)%10=12 := by
    simpa using hlast
  have heq5 : (tail4 (Q 227)+1)%10+
      (tail4 (Q 227)+exitCarry (prefix5 (Q 227)) 1)%10=12 :=
    (Nat.add_comm _ _).trans hsum5
  have hs15 := nonnine_cell_unique (tail4 (Q 227)) 15 1
    (exitCarry (prefix5 (Q 227)) 1) 1 hsbound (by decide) (by decide) ha5 (by decide)
    hin5 heq5
    (by rw [heq5]; decide)
  have hpref : aligned (prefix5 (Q 227)) 1 1=[13]++P0 := by
    have he := hraw5.1
    rw [hs15.1,hs15.2] at he
    change (aligned (prefix5 (Q 227)) 1 1)++[12]=([13]++P0)++[12] at he
    exact List.append_cancel_right he
  have hhigh := hraw5.2
  rw [hs15.1] at hhigh
  change exitCarry (prefix5 (Q 227)).reverse 1=0 at hhigh
  obtain ⟨S,hSrow,hS,hSL,hSH,hP0⟩ :=
    remove_closing_thirteen (prefix5 (Q 227)) P0 hP5 hs15.2 hhigh hpref
  have hrow227 : Q 227=(6::S)++[15,12,9,13,12] := by
    rw [hs15.1,hSrow] at hs227
    exact hs227
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot] at h0
  have hP : bounded P0 := by
    intro y hy
    exact h0.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hnext := phase0_six_twelve_successor P0 (Q 1)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0)
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hnext] at h1
  have hR : bounded (openingPrefix P0) := by
    intro y hy
    exact h1.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  exact ⟨S,hrow227,hS,hSL,hSH,hP0,hnext,hP,hR⟩

theorem checked_left_root_eight_fifth_six_twelve_prefix_coupling
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[12,6,0,8,6,2]) :
    ∃ S, rowFn rows 227=(6::S)++[15,12,9,13,12] ∧
      bounded S ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧
      P0=aligned S 0 1 ∧
      rowFn rows 1=openingPrefix P0++[9,6,8,14,8] ∧
      bounded P0 ∧ bounded (openingPrefix P0) :=
  returning_left_root_eight_fifth_six_twelve_prefix_coupling (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_left_root_eight_fifth_six_twelve_prefix_coupling
#print axioms checked_left_root_eight_fifth_six_twelve_prefix_coupling
end UniformCapLeftTailDynamics
