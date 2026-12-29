import Init

namespace N76UniformCapPrefixGraph
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The first two cap coefficients of the raw normalization window.
`e` is a third source coefficient only when the original frame advances;
`beta` is the actual incoming reverse carry from the omitted suffix. -/
def localStep (H m : Bool) (u a b e beta : Nat) : Option (Nat × Nat) :=
  let c := u/10
  let d := (u+c)%10
  let betaB := if m then (e+beta)/10 else beta
  let hb := (b+betaB)/10
  let ha := (a+hb)/10
  let la := (a+c)%10
  let lb := (b+(a+c)/10)%10
  let le := (e+(b+(a+c)/10)/10)%10
  let ra := (a+hb)%10
  let rb := (b+betaB)%10
  let re := (e+beta)%10
  let collar := (u+ha)%10
  let first := la+(if H then collar else ra)
  if (H || decide (collar=d)) && (!m || decide (first=d+d)) then
    if m then some (lb+(if H then ra else rb), le+(if H then rb else re))
    else some (first,lb+(if H then ra else rb))
  else none

/-- A deliberately relaxed local edge: all omitted right continuations
are represented by one arbitrary binary reverse carry. -/
def LocalEdge (H m : Bool) (u a b y z : Nat) : Prop :=
  ∃ e beta : Nat, e≤18 ∧ beta≤1 ∧ (m=false → e=0) ∧
    localStep H m u a b e beta=some (y,z)

end N76UniformCapPrefixGraph
