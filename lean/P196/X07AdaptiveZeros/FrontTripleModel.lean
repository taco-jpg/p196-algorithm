import P196.X07AdaptiveZeros.FrontPairModel

/-! Retain one further coefficient behind the existing two-cell zero front.
The first two coordinates still use frontPairStep. The inlet into its far
coefficient is computed from the third coefficient and its binary inlet.
Actual complete-word adapters are separate from this pure finite model. -/
namespace X07AdaptiveZeros

def frontThirdStep (g p f t u : Nat) : Nat :=
  let e := (t+u)/10
  let c := (f+e)/10
  let b := (p+c)/10
  let h := (f+p/10)/10
  if g=0 then
    if b=1 then (f+e)%10+(f+p/10)%10
    else (t+u)%10+(t+h)%10
  else (f+e)%10+(t+h)%10

def frontTripleStep (g p f t u : Nat) : Nat × Nat × Nat :=
  let v := frontPairStep g p f ((t+u)/10)
  (v.1,v.2,frontThirdStep g p f t u)

theorem front_triple_projection (g p f t u : Nat) :
    ((frontTripleStep g p f t u).1,(frontTripleStep g p f t u).2.1)=
      frontPairStep g p f ((t+u)/10) := by rfl

theorem front_third_bounded (g p f t u : Nat) :
    frontThirdStep g p f t u≤18 := by
  unfold frontThirdStep
  dsimp only
  split
  · split <;> omega
  · omega

#print axioms front_triple_projection
#print axioms front_third_bounded
end X07AdaptiveZeros
