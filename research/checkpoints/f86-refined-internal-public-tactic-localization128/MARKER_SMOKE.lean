import Lean
example (n : Nat) (h : n = 0) : n = 0 := by
  run_tac do
    let handle ← IO.FS.Handle.mk "/dev/stdout" .append
    handle.putStr "P196_REFINED_PUBLIC_PROGRESS SMOKE_BEGIN\n"
    handle.flush
  exact h
