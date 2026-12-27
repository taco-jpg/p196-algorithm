import P196.Actual196AZeroTenClockGapBound

/-!
# The second tag0 return has no following physical column

Four coefficient nines followed by16 leave two exact carry frames.
Neither frame has a next transition, even when that next output is
allowed to be any coefficient in Fin19. The same-row lift is separate.
These are source certificates; strict compilation remains pending.
-/

namespace Actual196AZeroTagZeroSecondReturnFinite

open Actual196AZeroTenClockGapBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (i wanted : Nat)
    (s : Frame) (next : List Frame) : Decidable (Certificate i wanted s next) :=
  Actual196AZeroTenClockGapBound.certificateDecidable i wanted s next

attribute [local irreducible] Certificate

def afterReturn : List Frame :=
  [⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,0,1,0,1,1⟩⟩⟩,
   ⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,0,1,0,1,1⟩⟩⟩]

private theorem return_0 :
    Certificate 5 16 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) afterReturn := by
  decide +kernel

private theorem return_1 :
    Certificate 5 16 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) afterReturn := by
  decide +kernel

private theorem return_2 :
    Certificate 5 16 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩⟩⟩) afterReturn := by
  decide +kernel

private theorem return_3 :
    Certificate 5 16 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) afterReturn := by
  decide +kernel

private theorem return_4 :
    Certificate 5 16 (⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) afterReturn := by
  decide +kernel

private theorem stop_0 :
    ∀ wanted : Fin 19, Certificate 6 wanted.val (⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,0,1,0,1,1⟩⟩⟩) [] := by
  decide +kernel

private theorem stop_1 :
    ∀ wanted : Fin 19, Certificate 6 wanted.val (⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,1,0,0,1,0,1,1⟩⟩⟩) [] := by
  decide +kernel

private theorem return_certificate (s : Frame) (hs : s ∈ level 4) :
    Certificate 5 16 s afterReturn := by
  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact return_0
  · exact return_1
  · exact return_2
  · exact return_3
  · exact return_4

private theorem stop_certificate (s : Frame) (hs : s ∈ afterReturn)
    (wanted : Fin 19) : Certificate 6 wanted.val s [] := by
  simp only [afterReturn,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact stop_0 wanted
  · exact stop_1 wanted

/-- No output coefficient is prescribed after the return. -/
theorem no_sixth_step (wanted : Fin 19) (f : Nat → Frame)
    (h0 : f 0 = initial)
    (hnext : ∀ n, n < 4 → Next (n+1) 9 (f n) (f (n+1)))
    (hreturn : Next 5 16 (f 4) (f 5))
    (hfree : Next 6 wanted.val (f 5) (f 6)) : False := by
  have hmem : ∀ n, n ≤ 4 → f n ∈ level n := by
    intro n
    induction n with
    | zero =>
        intro _hn
        rw [h0]
        decide +kernel
    | succ n ih =>
        intro hn
        exact ten_next_mem n (by omega) (f n) (f (n+1))
          (ih (by omega)) (hnext n (by omega))
  have hr : f 5 ∈ afterReturn :=
    ten_certificate_mem 5 16 (f 4) (f 5) afterReturn
      (return_certificate (f 4) (hmem 4 (by decide))) hreturn
  have hbad : f 6 ∈ ([] : List Frame) :=
    ten_certificate_mem 6 wanted.val (f 5) (f 6) []
      (stop_certificate (f 5) hr wanted) hfree
  exact List.not_mem_nil hbad

#print axioms no_sixth_step
end Actual196AZeroTagZeroSecondReturnFinite
