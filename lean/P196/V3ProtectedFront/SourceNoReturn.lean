import P196.V3ProtectedFront.Horizon
import P196.V3ProtectedFront.Uniqueness

/-! A source-bound obstruction, not an exclusion of arbitrary rec0 caps.
At time240 the two captured original families cannot return to either
original family, even with changed neutral and inner reserves. -/
namespace V3ProtectedFront.SourceNoReturn
open Agent120.Neutral (orbit)
open V3ProtectedFront.Observation V3ProtectedFront.Horizon
open V3ProtectedFront.Uniqueness
set_option Elab.async false

theorem original_no_240_return
    (neutral a inner neutral' b inner' : Nat) (c d : Fin 2)
    (ha : 1≤a) :
    orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) 240 ≠
      SourceCapture.originalValue neutral' (b+1) inner' d := by
  intro hreturn
  obtain ⟨q,s,p,hview,hcert,hphase,hposition⟩ :=
    original_front_240 neutral a inner c ha
  obtain ⟨htarget,hctarget,hptarget,hpositive⟩ :=
    original_source_view neutral' b inner' d
  have hvtarget :
      View (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) 240)
        (b+1) (initialState d) := by
    rw [hreturn]
    exact htarget
  have hsamephase : s.phase=(initialState d).phase := hphase
  have hsameposition := certified_position_unique
    (orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) 240)
    q (b+1) p 23 s (initialState d)
    hview hvtarget hsamephase hcert hctarget
  rcases hposition with hposition | hposition <;> omega

#print axioms original_no_240_return
end V3ProtectedFront.SourceNoReturn
