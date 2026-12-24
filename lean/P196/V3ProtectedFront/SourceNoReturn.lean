import P196.V3ProtectedFront.ReturnTiming

/-! The source-specific time240 obstruction is a direct consequence of
the exact general return timing. No arbitrary rec0 cap is excluded. -/
namespace V3ProtectedFront.SourceNoReturn
open Agent120.Neutral (orbit)
open V3ProtectedFront.Observation V3ProtectedFront.Horizon
open V3ProtectedFront.ReturnTiming
set_option Elab.async false

theorem original_no_240_return
    (neutral a inner neutral' b inner' : Nat) (c d : Fin 2)
    (ha : 1≤a) :
    orbit 10 (SourceCapture.originalValue neutral (a+1) inner c) 240 ≠
      SourceCapture.originalValue neutral' (b+1) inner' d := by
  intro hreturn
  have htime := original_return_time neutral a inner neutral' b inner' 240 c d
    (original_reached_240 neutral a inner c ha) hreturn
  omega

#print axioms original_no_240_return
end V3ProtectedFront.SourceNoReturn
