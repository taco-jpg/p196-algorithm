import P196.NeutralNineCap.CompatiblePair17413
import P196.NeutralNineCap.AutomaticWidth
import P196.N228ClosingTail.RootSuffix

/-!
Transport of the original terminal-pair necessity to the free RIGHT cap.
The LEFT cap and RIGHT cap use the same actual transmitted carry throughout
the original 228 rows, including the closing edge. No width, nonempty or
fixed-carry premise is added.
-/
namespace NeutralNineCompatiblePair
open NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem remove_neutral_collar_from_suffix
    (P R U : List Nat) (s : Nat) (hs : s=1 ∨ s=10)
    (h : (P++[9,9])++([9,9]++R)=U++[s,4]) :
    ∃ V, R=V++[s,4] := by
  have hr : R.reverse++(9::9::9::9::P.reverse)=4::s::U.reverse := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_nil,List.cons_append,List.append_assoc]
      using congrArg List.reverse h
  cases hrev : R.reverse with
  | nil =>
    have he : (9::9::9::9::P.reverse)=4::s::U.reverse := by
      simpa only [hrev,List.nil_append] using hr
    have hbad : (9:Nat)=4 := (List.cons.inj he).1
    omega
  | cons a B =>
    cases B with
    | nil =>
      have he : (a::9::9::9::9::P.reverse)=4::s::U.reverse := by
        simpa only [hrev,List.cons_append,List.nil_append] using hr
      have hbad : (9:Nat)=s := (List.cons.inj (List.cons.inj he).2).1
      rcases hs with hs|hs <;> omega
    | cons b B =>
      have he : (a::b::(B++(9::9::9::9::P.reverse)))=4::s::U.reverse := by
        simpa only [hrev,List.cons_append] using hr
      have ha : a=4 := (List.cons.inj he).1
      have hb : b=s := (List.cons.inj (List.cons.inj he).2).1
      refine ⟨B.reverse,?_⟩
      simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
        List.singleton_append,ha,hb] using congrArg List.reverse hrev

/-- Every independent root of a compatible RIGHT cap has one of the two
original terminal pairs. The arbitrary finite preceding RIGHT cells remain. -/
theorem compatible_right_root_suffix (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (k : Fin 3) :
    ∃ U s, (s=1 ∨ s=10) ∧ R (76*k.val)=U++[s,4] := by
  have hn := NeutralNineCap.returning_neutral_rows_nonempty
    (fun t => leftCarry (P t) t) R hR
  have hj := first228_of_compatible_caps P R hL hR hn
  have hlen : 2≤(joined P R (76*k.val)).length := by
    simp only [joined,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨U,s,hs,h⟩ := N228ClosingTail.first228_root_suffix
    (joined P R) hj k hlen
  obtain ⟨V,hV⟩ := remove_neutral_collar_from_suffix
    (P (76*k.val)) (R (76*k.val)) U s hs (by simpa only [joined] using h)
  exact ⟨V,s,hs,hV⟩

/-- The same actual returning RIGHT stream has at least two free cells at
every original row. The automatic-width theorem supplies transport. -/
theorem compatible_right_width_ge_two (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (t : Nat) (ht : t<228) :
    2≤(R t).length := by
  obtain ⟨U,s,hs,hroot⟩ := compatible_right_root_suffix P R hL hR ⟨0,by decide⟩
  have hzero : R 0=U++[s,4] := by simpa using hroot
  have hw := NeutralNineCap.returning_neutral_constant_width
    (fun t => leftCarry (P t) t) R hR t ht
  rw [hw,hzero]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms compatible_right_root_suffix
#print axioms compatible_right_width_ge_two
end NeutralNineCompatiblePair
