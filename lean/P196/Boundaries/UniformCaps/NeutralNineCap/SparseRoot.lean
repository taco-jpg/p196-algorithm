import P196.Boundaries.UniformCaps.NeutralNineCap.Charge
import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd

/-! A root support consequence for actual neutral-nine returns, at every
positive constant width. The terminal4/13 theorem is imported unchanged;
the new conclusion combines its physical boundary with neutral root charge.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem neutral_root_terminal_fields (c : Nat) (hc : c≤1) :
    TerminalRightEnd.Fields (rightFrame (tableFrame 0) c (9*c) 9) (9*c) (9*c) := by
  exact ⟨hc,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Reuse the existing arbitrary-prefix terminal theorem for the genuine
phase-zero neutral right frame. The left synthetic border remains explicit. -/
theorem returning_neutral_root_terminal (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (P : List Nat) (a : Nat)
    (hroot : Q 0=P++[a]) : a=4 ∨ a=13 := by
  have hs := h 0 (by decide)
  have ha : Accept (rightFrame (tableFrame 0) (C 0) (9*C 0) 9)
      (([9,9]++P)++[a]) ([9,9]++Q 1) := by
    simpa only [hroot,Nat.zero_mod,Nat.zero_add,List.append_assoc] using hs.2
  exact TerminalRightEnd.last_coefficient _ (9*C 0) (9*C 0)
    (neutral_root_terminal_fields (C 0) hs.1) ([9,9]++P) ([9,9]++Q 1) a ha

private theorem copies_nine_singleton (n : Nat) :
    copies [9] n=List.replicate n 9 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies_succ,ih,List.singleton_append,List.replicate_succ]

private theorem neutral_prefix_charge (n : Nat) :
    alternatingSum (List.replicate n 9)=if n%2=0 then 0 else 9 := by
  have h := alternating_copies_odd [9] (by decide) n
  rw [copies_nine_singleton] at h
  simpa only [alternatingSum,Int.sub_zero] using h

/-- An arbitrarily long neutral prefix followed by its only possible defect
cannot be the root of a genuine228 neutral right-cap return. This covers
both width parities; it is not a bounded-width enumeration. -/
theorem returning_neutral_root_not_single_terminal (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) (n a : Nat) :
    Q 0≠List.replicate n 9++[a] := by
  intro hroot
  have ht := returning_neutral_root_terminal C Q h (List.replicate n 9) a hroot
  have hr := returning_neutral_root_charge C Q hW hpos h
  rw [hroot,alternatingSum_append,neutral_prefix_charge] at hr
  simp only [List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Nat.zero_add,alternatingSum,Int.sub_zero] at hr
  by_cases he : n%2=0
  · have hn : (n+1)%2≠0 := by omega
    rcases ht with rfl|rfl <;>
      simp only [he,hn,ite_true,ite_false,paritySign_mod,Int.one_mul,Int.zero_add] at hr <;>
      omega
  · have hn : (n+1)%2=0 := by omega
    rcases ht with rfl|rfl <;>
      simp only [he,hn,ite_true,ite_false,paritySign_mod,Int.neg_mul,Int.one_mul] at hr <;>
      omega

/-- Every actual neutral right-cap return contains at least two non-nine
coefficients at phase zero. One lies at the real physical terminal4/13;
the charge condition forces another coefficient in the preceding prefix. -/
theorem returning_neutral_root_two_defects (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hpos : 0<(Q 0).length)
    (h : ReturningNeutralRightCap C Q) :
    2≤((Q 0).filter (fun x => decide (x≠9))).length := by
  rcases List.eq_nil_or_concat (Q 0) with hz|⟨P,a,hroot⟩
  · simp only [hz,List.length_nil] at hpos
    omega
  · rw [List.concat_eq_append] at hroot
    have ha := returning_neutral_root_terminal C Q h P a hroot
    have han : a≠9 := by rcases ha with rfl|rfl <;> decide
    have hPn : P≠List.replicate P.length 9 := by
      intro hp
      have hh := returning_neutral_root_not_single_terminal C Q hW hpos h P.length a
      apply hh
      exact hroot.trans (congrArg (fun W : List Nat => W++[a]) hp)
    have hcount : 0<(P.filter (fun x => decide (x≠9))).length := by
      apply Classical.byContradiction
      intro hn
      have hz : P.filter (fun x => decide (x≠9))=[] :=
        List.length_eq_zero_iff.mp (by omega)
      have hall : ∀ x ∈ P, x=9 := by
        intro x hx
        have hh := (List.filter_eq_nil_iff.mp hz) x hx
        simpa using hh
      exact hPn (List.eq_replicate_of_mem hall)
    rw [hroot,List.filter_append]
    simp only [List.filter_cons,decide_eq_true han,ite_true,List.filter_nil,
      List.length_append,List.length_cons,List.length_nil]
    omega

#print axioms returning_neutral_root_terminal
#print axioms returning_neutral_root_not_single_terminal
#print axioms returning_neutral_root_two_defects
end NeutralNineCap
