import P196.UniformCapLeftTailDynamics.RootEightClosingFifth
import P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges
import P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain

/-! The complete closing prefix for every remaining sixth coefficient of
the original root ending [j,6,0,8,6,2]. The actual final row determines both
the original root prefix and its true preceding carry; no new return is
assigned to the aligned image. -/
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
set_option maxHeartbeats 4000000

private theorem closing_six_scalar (j s c : Nat)
    (hj : 3≤j) (hs : s≤18) (hc : c≤1)
    (hout : (s+c)/10=1)
    (hsum : j=(s+c)%10+(s+1)%10) :
    11≤s ∧ (s+1)/10=1 ∧ s=(j+19)/2 ∧ c=(j+1)%2 := by
  have hs9 : 9≤s := by omega
  have hs11 : 11≤s := by
    by_cases hbig : 11≤s
    · exact hbig
    · have hsmall : s=9 ∨ s=10 := by omega
      rcases hsmall with rfl | rfl
      · have hc1 : c=1 := by omega
        rw [hc1] at hsum
        change j=0 at hsum
        omega
      · have hq : (10+c)/10=1 := by omega
        have he := Nat.mod_add_div (10+c) 10
        rw [hq] at he
        have hm : (10+c)%10=c := by omega
        rw [hm] at hsum
        change j=c+1 at hsum
        omega
  have hhigh : (s+1)/10=1 := by omega
  have hlo := Nat.mod_add_div (s+c) 10
  have hhi := Nat.mod_add_div (s+1) 10
  rw [hout] at hlo
  rw [hhigh] at hhi
  have hlinear : j+19=2*s+c := by omega
  refine ⟨hs11,hhigh,?_,?_⟩ <;> omega

private theorem remove_closing_thirteen_ports (T P : List Nat)
    (hT : bounded T) (hh : exitCarry T.reverse 1=0)
    (he : aligned T 1 1=[13]++P) :
    ∃ S, T=6::S ∧ bounded S ∧ exitCarry T 1=exitCarry S 0 ∧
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
      ha (by decide) (by decide) hc (by decide) hout hhead
      (by rw [hhead]; decide)
    rcases hi with ⟨rfl,hzero⟩
    refine ⟨S,rfl,hS,rfl,hzero,?_⟩
    rw [aligned_cons,hzero] at he
    change (13::aligned S 0 1)=13::P at he
    exact (List.cons.inj he).2.symm

/-- The same physical closing word gives an exact fifth coefficient and
an exact forward port, together with its full aligned root prefix. -/
theorem returning_left_root_eight_fifth_six_closing_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (j : Nat) (hroot : Q 0=P0++[j,6,0,8,6,2]) :
    ∃ S, Q 227=(6::S)++[(j+19)/2,12,9,13,12] ∧
      bounded S ∧ exitCarry S 0=(j+1)%2 ∧ exitCarry S.reverse 1=0 ∧
      P0=aligned S 0 1 ∧ prefix5 (Q 227)=6::S ∧
      exitCarry (prefix5 (Q 227)) 1=(j+1)%2 ∧ bounded P0 := by
  have hroot8 : Q 0=(P0++[j,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hsix : tail4 (Q 0)=6 := by
    rw [hroot]
    simp [tail4,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hdomain := returning_left_root_eight_fifth_six_sixth_domain
    Q h (P0++[j,6,0]) hroot8 hsix
  have hjtail : (prefix5 (Q 0)).getLastD 0=j := by
    rw [hroot]
    simp [prefix5,prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  rw [hjtail] at hdomain
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hdomain
  have hj : 3≤j := by omega
  have hwidth : 6≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw227 : 5≤(Q 227).length := by
    rw [returning_left_constant_width 0 Q h 227 (by decide)]
    omega
  have hd := returning_left_root_eight_closing_data
    Q h (P0++[j,6,0]) hroot8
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
    (prefix4 (Q 227)) (P0++[j]) (tail3 (Q 227)) 6 hin4
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227four)
  have heq4 : (tail3 (Q 227)+1)%10+
      (tail3 (Q 227)+exitCarry (prefix4 (Q 227)) 1)%10=6 :=
    (Nat.add_comm _ _).trans hraw4.symm
  have hm12 := nonnine_cell_unique (tail3 (Q 227)) 12 1
    (exitCarry (prefix4 (Q 227)) 1) 1 hm (by decide) (by decide) ha4 (by decide)
    hin4 heq4 (by rw [heq4]; decide)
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
    (prefix5 (Q 227)) P0 (tail4 (Q 227)) j hin5
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227five)
  have hlast := congrArg (fun A : List Nat => A.reverse.headD 0) hraw5.1
  have hsum5 : (tail4 (Q 227)+exitCarry (prefix5 (Q 227)) 1)%10+
      (tail4 (Q 227)+1)%10=j := by
    simpa using hlast
  have hcalc := closing_six_scalar j (tail4 (Q 227))
    (exitCarry (prefix5 (Q 227)) 1) hj hsbound ha5 hin5 hsum5.symm
  have hpref : aligned (prefix5 (Q 227)) 1 1=[13]++P0 := by
    have he := hraw5.1
    rw [hcalc.2.1,hsum5] at he
    change (aligned (prefix5 (Q 227)) 1 1)++[j]=([13]++P0)++[j] at he
    exact List.append_cancel_right he
  have hhigh := hraw5.2
  rw [hcalc.2.1] at hhigh
  obtain ⟨S,hSrow,hS,hforward,hreverse,hP0⟩ :=
    remove_closing_thirteen_ports (prefix5 (Q 227)) P0 hP5 hhigh hpref
  have hrow227 : Q 227=(6::S)++[(j+19)/2,12,9,13,12] := by
    rw [hcalc.2.2.1,hSrow] at hs227
    exact hs227
  have hSforward : exitCarry S 0=(j+1)%2 :=
    hforward.symm.trans hcalc.2.2.2
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hroot] at h0
  have hP0bounded : bounded P0 := by
    intro y hy
    exact h0.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  exact ⟨S,hrow227,hS,hSforward,hreverse,hP0,hSrow,hcalc.2.2.2,hP0bounded⟩

theorem checked_left_root_eight_fifth_six_closing_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (j : Nat) (hroot : rowFn rows 0=P0++[j,6,0,8,6,2]) :
    ∃ S, rowFn rows 227=(6::S)++[(j+19)/2,12,9,13,12] ∧
      bounded S ∧ exitCarry S 0=(j+1)%2 ∧ exitCarry S.reverse 1=0 ∧
      P0=aligned S 0 1 ∧ prefix5 (rowFn rows 227)=6::S ∧
      exitCarry (prefix5 (rowFn rows 227)) 1=(j+1)%2 ∧ bounded P0 :=
  returning_left_root_eight_fifth_six_closing_prefix (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 j hroot

#print axioms returning_left_root_eight_fifth_six_closing_prefix
#print axioms checked_left_root_eight_fifth_six_closing_prefix
end UniformCapLeftTailDynamics
