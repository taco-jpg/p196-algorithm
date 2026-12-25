import P196.Boundaries.UniformCaps.NeutralNineCap.CompatiblePair17413
import P196.Boundaries.UniformCaps.NeutralNineCap.AutomaticWidth
import P196.Boundaries.Seam228.ClosingTail.RootSuffixThird

/-!
Transport of the original three-cell suffix necessity to the free RIGHT cap.
The LEFT cap and RIGHT cap use the same actual transmitted carry throughout
the original 228 rows, including the closing edge. No width, nonempty or
fixed-carry premise is added.
-/
namespace NeutralNineCompatiblePair
open NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem remove_neutral_collar_from_three_suffix
    (P R A : List Nat) (d u : Nat)
    (hu : u=1 ∨ u=10)
    (hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14)
    (h : (P++[9,9])++([9,9]++R)=A++[d,u,4]) :
    ∃ V, R=V++[d,u,4] := by
  have hr : R.reverse++(9::9::9::9::P.reverse)=4::u::d::A.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_nil,List.cons_append,List.append_assoc]
      using congrArg List.reverse h
  cases hrev : R.reverse with
  | nil =>
    have he : (9::9::9::9::P.reverse)=4::u::d::A.reverse := by
      simpa only [hrev,List.nil_append] using hr
    have hbad : (9:Nat)=4 := (List.cons.inj he).1
    omega
  | cons a B =>
    cases B with
    | nil =>
      have he : (a::9::9::9::9::P.reverse)=4::u::d::A.reverse := by
        simpa only [hrev,List.cons_append,List.nil_append] using hr
      have hbad : (9:Nat)=u := (List.cons.inj (List.cons.inj he).2).1
      rcases hu with hu|hu <;> omega
    | cons b C =>
      cases C with
      | nil =>
        have he : (a::b::9::9::9::9::P.reverse)=4::u::d::A.reverse := by
          simpa only [hrev,List.cons_append,List.nil_append] using hr
        have hbad : (9:Nat)=d :=
          (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).1
        rcases hd with hd|hd|hd|hd|hd|hd <;> omega
      | cons c C =>
        have he : (a::b::c::(C++(9::9::9::9::P.reverse)))=
            4::u::d::A.reverse := by
          simpa only [hrev,List.cons_append] using hr
        have ha : a=4 := (List.cons.inj he).1
        have hb : b=u := (List.cons.inj (List.cons.inj he).2).1
        have hc : c=d :=
          (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).1
        refine ⟨C.reverse,?_⟩
        simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
          List.singleton_append,ha,hb,hc] using congrArg List.reverse hrev

/-- The original three-cell suffix relation holds at each compatible
RIGHT root, with the same actual carries and arbitrary earlier cells. -/
theorem compatible_right_root_third_last (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (k : Fin 3) :
    ∃ A d u, (u=1 ∨ u=10) ∧
      (d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14) ∧
      R (76*k.val)=A++[d,u,4] := by
  have hn := NeutralNineCap.returning_neutral_rows_nonempty
    (fun t => leftCarry (P t) t) R hR
  have hj := first228_of_compatible_caps P R hL hR hn
  have hlen : 3≤(joined P R (76*k.val)).length := by
    simp only [joined,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨A,d,u,hu,hd,h⟩ := N228ClosingTail.first228_root_third_last
    (joined P R) hj k hlen
  obtain ⟨V,hV⟩ := remove_neutral_collar_from_three_suffix
    (P (76*k.val)) (R (76*k.val)) A d u hu hd
    (by simpa only [joined] using h)
  exact ⟨V,d,u,hu,hd,hV⟩

/-- The compatible returning RIGHT cap has at least three free cells
at every original row; no independent width premise is used. -/
theorem compatible_right_width_ge_three (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (t : Nat) (ht : t<228) :
    3≤(R t).length := by
  obtain ⟨A,d,u,hu,hd,hroot⟩ :=
    compatible_right_root_third_last P R hL hR ⟨0,by decide⟩
  have hzero : R 0=A++[d,u,4] := by simpa using hroot
  have hw := NeutralNineCap.returning_neutral_constant_width
    (fun t => leftCarry (P t) t) R hR t ht
  rw [hw,hzero]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms compatible_right_root_third_last
#print axioms compatible_right_width_ge_three
end NeutralNineCompatiblePair
