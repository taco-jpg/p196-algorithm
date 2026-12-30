import P196.Agent104P620Witness.ActualPrefix

/-!
The retained H9 parent eight-prefix forces word width at least16.
This is a reflection consequence for the SAME columnSum word, independent
of the parent bits and of any inverse table. It introduces no age premise.
At width15 the odd central coefficient11 is impossible.
-/
namespace Actual196C2BOneHNineParentEightWidth

open DecimalDigits SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_prefix_fields
    (q : Nat → Nat) (a b s : Nat)
    (hp : wordPrefix q 8=[9,14,2+9*a,5+9*b,4+9*s,5,9,11]) :
    q 0=9 ∧ q 1=14 ∧ q 3=5+9*b ∧ q 4=4+9*s ∧
      q 5=5 ∧ q 6=9 ∧ q 7=11 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have h6 := congrArg (fun xs : List Nat => xs.getD 6 0) hp
  have h7 := congrArg (fun xs : List Nat => xs.getD 7 0) hp
  change q 0=9 at h0
  change q 1=14 at h1
  change q 3=5+9*b at h3
  change q 4=4+9*s at h4
  change q 5=5 at h5
  change q 6=9 at h6
  change q 7=11 at h7
  exact ⟨h0,h1,h3,h4,h5,h6,h7⟩

theorem hnine_parent_eight_width_at_least_sixteen
    (L a b s : Nat) (d : Nat → Nat)
    (hL : 8≤L)
    (hp : wordPrefix (columnSum d L) 8=
      [9,14,2+9*a,5+9*b,4+9*s,5,9,11]) :
    16≤L := by
  rcases selected_prefix_fields (columnSum d L) a b s hp with
    ⟨h0,h1,h3,h4,h5,h6,h7⟩
  by_cases hlarge : 16≤L
  · exact hlarge
  · have hcases : L=8 ∨ L=9 ∨ L=10 ∨ L=11 ∨ L=12 ∨ L=13 ∨ L=14 ∨ L=15 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hreflect := columnSum_symmetric d 8 7 (by decide)
      change columnSum d 8 7=columnSum d 8 0 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 9 7 (by decide)
      change columnSum d 9 7=columnSum d 9 1 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 10 6 (by decide)
      change columnSum d 10 6=columnSum d 10 3 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 11 7 (by decide)
      change columnSum d 11 7=columnSum d 11 3 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 12 7 (by decide)
      change columnSum d 12 7=columnSum d 12 4 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 13 7 (by decide)
      change columnSum d 13 7=columnSum d 13 5 at hreflect
      omega
    · have hreflect := columnSum_symmetric d 14 7 (by decide)
      change columnSum d 14 7=columnSum d 14 6 at hreflect
      omega
    · change d 7+d 7=11 at h7
      omega

#print axioms hnine_parent_eight_width_at_least_sixteen

end Actual196C2BOneHNineParentEightWidth
