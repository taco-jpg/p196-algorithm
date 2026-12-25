import P196.UniformCapGluing.RightPrefixThree

/-! A definitionally exact arithmetic evaluator for the accepted raw
three-cell step. This changes no guard, port, or arithmetic convention. -/
namespace N76RightPrefixThree
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def arithmeticStep3 (H m : Bool) (u a b q e beta : Nat) :
    Option (Nat × Nat × Nat) :=
  let d := (u+u/10)%10
  let v := d+d
  let lc0 := (u+u/10)/10
  let lc1 := (u+lc0)/10
  let l0 := (u+u/10)%10
  let l1 := (u+lc0)%10
  let la := (a+lc1)%10
  let lb := (b+(a+lc1)/10)%10
  let lq := (q+(b+(a+lc1)/10)/10)%10
  let le := (e+(q+(b+(a+lc1)/10)/10)/10)%10
  let gamma := if m then (e+beta)/10 else beta
  let re := (e+beta)%10
  let rq := (q+gamma)%10
  let rb := (b+(q+gamma)/10)%10
  let ra := (a+(b+(q+gamma)/10)/10)%10
  let rc := (a+(b+(q+gamma)/10)/10)/10
  let r1 := (u+rc)%10
  let r0 := (u+(u+rc)/10)%10
  let w0 := l0+(if H then d else r0)
  let w1 := l1+(if H then r0 else r1)
  let w2 := la+(if H then r1 else ra)
  let w3 := lb+(if H then ra else rb)
  let w4 := lq+(if H then rb else rq)
  let w5 := le+(if H then rq else re)
  if m then
    if [w0,w1,w2]=[v,v,v] then some (w3,w4,w5) else none
  else
    if [w0,w1]=[v,v] then some (w2,w3,w4) else none

/-- Full normalization and collar guards are retained for arbitrary natural
inputs, not merely the bounded table cases. -/
theorem localStep3_eq_arithmetic (H m : Bool) (u a b q e beta : Nat) :
    localStep3 H m u a b q e beta=arithmeticStep3 H m u a b q e beta := by
  cases H <;> cases m <;> rfl

#print axioms localStep3_eq_arithmetic
end N76RightPrefixThree

