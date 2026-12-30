import P196.Boundaries.UniformCaps.NeutralNineCap.SparsePrefixCharge

/-! Charge consequences used in the support obstruction for actual neutral
right-cap returns. The all-nine prefix formula is reused from SparseRoot.
No new finite tail classification is introduced here. -/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem prefix_nines_of_no_defects (P : List Nat)
    (hz : (P.filter (fun x => decide (x≠9))).length=0) :
    P=List.replicate P.length 9 := by
  have he : P.filter (fun x => decide (x≠9))=[] := List.length_eq_zero.mp hz
  apply List.eq_replicate_of_mem
  intro x hx
  have hh := (List.filter_eq_nil_iff.mp he) x hx
  simpa using hh

/-- A bounded prefix with at most one non-nine coefficient cannot have the
same modulo-eleven alternating charge as its neutral prefix unless it is
entirely neutral. The coefficient bound rules out a nonzero multiple of11
as the difference from9. -/
theorem neutral_charge_sparse_prefix_is_nine (P : List Nat)
    (hb : bounded P)
    (hn : (P.filter (fun x => decide (x≠9))).length≤1)
    (hc : alternatingSum P%11=if P.length%2=0 then 0 else 9) :
    P=List.replicate P.length 9 := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    have hba : a≤18 := hb a (by simp)
    have hbP : bounded P := by
      intro x hx
      exact hb x (List.mem_cons_of_mem a hx)
    by_cases ha : a=9
    · subst a
      have hnP : (P.filter (fun x => decide (x≠9))).length≤1 := by
        simpa using hn
      have hcP : alternatingSum P%11=if P.length%2=0 then 0 else 9 := by
        simp only [List.length_cons,alternatingSum] at hc
        by_cases he : P.length%2=0
        · have ho : (P.length+1)%2≠0 := by omega
          simp only [he,ho,ite_true,ite_false] at hc ⊢
          omega
        · have he' : (P.length+1)%2=0 := by omega
          simp only [he,he',ite_true,ite_false] at hc ⊢
          omega
      have hp := ih hbP hnP hcP
      simp only [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons 9) hp
    · have hz : (P.filter (fun x => decide (x≠9))).length=0 := by
        simp only [List.filter_cons,decide_eq_true ha,ite_true,List.length_cons] at hn
        omega
      have hp := prefix_nines_of_no_defects P hz
      have hpc := neutral_prefix_charge P.length
      rw [← hp] at hpc
      simp only [List.length_cons,alternatingSum,hpc] at hc
      have hbad : a=9 := by
        by_cases he : P.length%2=0
        · have ho : (P.length+1)%2≠0 := by omega
          simp only [he,ho,ite_true,ite_false] at hc
          omega
        · have he' : (P.length+1)%2=0 := by omega
          simp only [he,he',ite_true,ite_false] at hc
          omega
      exact False.elim (ha hbad)

/-- The verified root charge leaves exactly the neutral prefix charge in
the root-tail branch1,4. This consequence retains the real228-edge return
and the positive constant-width premises of the root charge theorem. -/
theorem returning_neutral_one_four_prefix_charge (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (P : List Nat)
    (hroot : Q 0=P++[1,4]) :
    alternatingSum P%11=if P.length%2=0 then 0 else 9 := by
  have hr := returning_neutral_root_charge C Q hW hpos h
  rw [hroot,alternatingSum_append] at hr
  simp only [List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add,alternatingSum,Int.sub_zero] at hr
  have hl : (P.length+2)%2=P.length%2 := by omega
  by_cases he : P.length%2=0
  · simp only [hl,paritySign_mod,he,ite_true,Int.one_mul] at hr ⊢
    omega
  · simp only [hl,paritySign_mod,he,ite_false,Int.neg_mul,Int.one_mul] at hr ⊢
    omega

#print axioms prefix_nines_of_no_defects
#print axioms neutral_charge_sparse_prefix_is_nine
#print axioms returning_neutral_one_four_prefix_charge
end NeutralNineCap
