import P196.Boundaries.UniformCaps.NeutralNineCap.SparseCharge
import P196.Boundaries.UniformCaps.NeutralNineCap.SparseThree
import P196.Boundaries.UniformCaps.NeutralNineCap.RootTenGate

/-! A support obstruction for the actual neutral-nine right-cap return.
The existing finite suffix certificates, the neutral physical adapters,
and the already verified modulo-eleven charge are combined without a
bounded-width enumeration or any new suffix search certificate. -/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem returning_neutral_root_not_nines_ten_tail (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (n a : Nat) :
    Q 0≠List.replicate n 9++[a,10,4] := by
  intro hroot
  have ha := returning_neutral_root_ten_options C Q h (List.replicate n 9) a hroot
  have hr := returning_neutral_root_charge C Q hW hpos h
  rw [hroot,alternatingSum_append,neutral_prefix_charge] at hr
  simp only [List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Nat.zero_add,alternatingSum,Int.sub_zero] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : n%2=0
  · have hn : (n+3)%2≠0 := by omega
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [he,hn,paritySign_mod,ite_true,ite_false,Int.one_mul] at hr <;> omega
  · have hn : (n+3)%2=0 := by omega
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [he,hn,paritySign_mod,ite_true,ite_false,Int.neg_mul,Int.one_mul] at hr <;>
      omega

/-- The1,4 tail leaves neutral prefix charge. Zero or one defect in that
prefix would make it entirely neutral, contradicting the physical suffix
obstruction. Hence this branch needs two further defects. -/
theorem returning_neutral_one_four_prefix_two_defects (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (P : List Nat)
    (hroot : Q 0=P++[1,4]) :
    2≤(P.filter (fun x => decide (x≠9))).length := by
  by_cases hn : 2≤(P.filter (fun x => decide (x≠9))).length
  · exact hn
  have hs : (P.filter (fun x => decide (x≠9))).length≤1 := by omega
  have hb : bounded P := by
    intro x hx
    exact (h 0 (by decide)).2.1 x (by simp [hroot,hx])
  have hc := returning_neutral_one_four_prefix_charge C Q hW hpos h P hroot
  have hp := neutral_charge_sparse_prefix_is_nine P hb hs hc
  have hbad := returning_neutral_root_not_nines_one_four C Q h P.length
  exact False.elim (hbad (hroot.trans (congrArg (fun W : List Nat => W++[1,4]) hp)))

/-- The10,4 branch requires a non-neutral immediately preceding coefficient
by the existing RootTenGate alphabet. If that were the prefix's only defect,
its allowed values would contradict the forced root charge. -/
theorem returning_neutral_ten_four_prefix_two_defects (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (P : List Nat)
    (hroot : Q 0=P++[10,4]) :
    2≤(P.filter (fun x => decide (x≠9))).length := by
  by_cases hn : 2≤(P.filter (fun x => decide (x≠9))).length
  · exact hn
  have hs : (P.filter (fun x => decide (x≠9))).length≤1 := by omega
  rcases List.eq_nil_or_concat P with hp|⟨R,a,hp⟩
  · have hr := returning_neutral_root_charge C Q hW hpos h
    rw [hroot,hp] at hr
    simp [alternatingSum] at hr
  · rw [List.concat_eq_append] at hp
    have hroot' : Q 0=R++[a,10,4] := by
      simpa only [hp,List.append_assoc,List.singleton_append] using hroot
    have ha := returning_neutral_root_ten_options C Q h R a hroot'
    have han : a≠9 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      omega
    rw [hp,List.filter_append] at hs
    simp only [List.filter_cons,decide_eq_true han,ite_true,List.filter_nil,
      List.length_append,List.length_cons,List.length_nil] at hs
    have hz : (R.filter (fun x => decide (x≠9))).length=0 := by omega
    have hR := prefix_nines_of_no_defects R hz
    have hbad := returning_neutral_root_not_nines_ten_tail C Q hW hpos h R.length a
    exact False.elim (hbad (hroot'.trans (congrArg (fun W : List Nat => W++[a,10,4]) hR)))

/-- Every positive constant-width actual228 neutral right-cap return has
at least four coefficients different from9 in its phase-zero root. This is
an all-width consequence of the actual physical boundary and charge laws. -/
theorem returning_neutral_root_four_defects (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) :
    4≤((Q 0).filter (fun x => decide (x≠9))).length := by
  have htwo := returning_neutral_root_two_defects C Q hW hpos h
  have hlen : 2≤(Q 0).length := Nat.le_trans htwo
    (List.length_filter_le (fun x => decide (x≠9)) (Q 0))
  rcases List.eq_nil_or_concat (Q 0) with hz|⟨P,a,hroot⟩
  · simp only [hz,List.length_nil] at hlen
    omega
  · rw [List.concat_eq_append] at hroot
    rcases List.eq_nil_or_concat P with hp|⟨R,x,hp⟩
    · simp only [hroot,hp,List.nil_append,List.length_cons,List.length_nil] at hlen
      omega
    · rw [List.concat_eq_append] at hp
      have hroot' : Q 0=R++[x,a] := by
        simpa only [hp,List.append_assoc,List.singleton_append] using hroot
      have ha := (returning_neutral_root_terminal_four C Q h P a hroot).1
      subst a
      have hx := returning_neutral_root_penultimate_options C Q h R x 4 hroot'
      have hP : 2≤(R.filter (fun y => decide (y≠9))).length := by
        rcases hx with rfl|rfl
        · exact returning_neutral_one_four_prefix_two_defects C Q hW hpos h R hroot'
        · exact returning_neutral_ten_four_prefix_two_defects C Q hW hpos h R hroot'
      have ht : ([x,4].filter (fun y => decide (y≠9))).length=2 := by
        rcases hx with rfl|rfl <;> decide
      rw [hroot',List.filter_append,List.length_append,ht]
      omega

theorem returning_neutral_width_at_least_four (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) : 4≤(Q 0).length :=
  Nat.le_trans (returning_neutral_root_four_defects C Q hW hpos h)
    (List.length_filter_le (fun x => decide (x≠9)) (Q 0))

#print axioms returning_neutral_root_not_nines_ten_tail
#print axioms returning_neutral_one_four_prefix_two_defects
#print axioms returning_neutral_ten_four_prefix_two_defects
#print axioms returning_neutral_root_four_defects
#print axioms returning_neutral_width_at_least_four
end NeutralNineCap
