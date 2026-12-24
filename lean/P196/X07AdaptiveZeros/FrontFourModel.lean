import P196.X07AdaptiveZeros.FrontTripleModel

/-! Exact fourth-coordinate finite update, shared by physical adapters and certificates.
Declarations are extracted unchanged from FrontFourCycle; no new transition relation. -/
namespace X07AdaptiveZeros.FrontFourCycle

def frontFourthStep (g p f t v u : Nat) : Nat :=
  let e := (v+u)/10
  let c := (t+e)/10
  let b := (p+(f+c)/10)/10
  let rightT := (f+p/10)/10
  let rightV := (t+rightT)/10
  if g=0 then
    if b=1 then (t+e)%10+(t+rightT)%10
    else (v+u)%10+(v+rightV)%10
  else (t+e)%10+(v+rightV)%10

def frontFourStep (g p f t v u : Nat) : Nat × Nat × Nat × Nat :=
  let vNext := frontTripleStep g p f t ((v+u)/10)
  (vNext.1,vNext.2.1,vNext.2.2,frontFourthStep g p f t v u)

theorem front_four_projection (g p f t v u : Nat) :
    ((frontFourStep g p f t v u).1,
      (frontFourStep g p f t v u).2.1,
      (frontFourStep g p f t v u).2.2.1)=
        frontTripleStep g p f t ((v+u)/10) := by rfl

theorem front_fourth_bounded (g p f t v u : Nat) :
    frontFourthStep g p f t v u≤18 := by
  unfold frontFourthStep
  dsimp only
  split
  · split <;> omega
  · omega


#print axioms front_four_projection
#print axioms front_fourth_bounded
end X07AdaptiveZeros.FrontFourCycle
