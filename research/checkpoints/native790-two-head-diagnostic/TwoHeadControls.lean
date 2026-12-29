import TwoHeadDiagnostic
open Native790.TwoHeadDiagnostic

def controls : List LState := [([1,0],6),([3,13],12),([7,7],6),([14,5],12),([14,14],12),([15,3],12)]

def summarize : Stop→String×Nat×Nat
  | .width d q => ("width",d,q.1.length)
  | .returned d q => ("repeat",d,q.1.length)
  | .horizon d q => ("horizon",d,q.1.length)

#eval controls.map (fun q=>(q,summarize (run 50 100 q)))
