import Lean
set_option autoImplicit false
private def diagnosticPulse (s : String) : IO Unit := do
  let stream ← IO.getStderr
  stream.putStrLn s
  stream.flush
example : True := by
  run_tac (liftM (diagnosticPulse "P196_S12_TACTIC_DIAGNOSTIC_OK") : Lean.Elab.Tactic.TacticM Unit)
  trivial
