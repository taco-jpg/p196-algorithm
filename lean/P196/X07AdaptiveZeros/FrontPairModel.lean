import P196.X07AdaptiveZeros.Potential

/-! Two retained coefficients outside one zero boundary. The farther
coefficient determines the incoming carry of the nearer coefficient.
The physical normalization theorem is a separate obligation. -/
namespace X07AdaptiveZeros

def frontPairStep (g p f e : Nat) : Nat × Nat :=
  let c := (f+e)/10
  let b := (p+c)/10
  let a := (p+c)%10+p%10
  if g=0 then
    if b=1 then (1,a)
    else (a,(f+e)%10+(f+p/10)%10)
  else (p%10+b,(p+c)%10+(f+p/10)%10)

/-- Projection to the existing one-neighbor transition, with the incoming
bit supplied by the retained farther coefficient. -/
theorem front_pair_near (g p f e : Nat) :
    (frontPairStep g p f e).1=frontStep g p ((f+e)/10) := by
  by_cases hg : g=0
  · by_cases hb : (p+(f+e)/10)/10=1
    · simp [frontPairStep,frontStep,hg,hb]
    · simp [frontPairStep,frontStep,hg,hb]
  · simp [frontPairStep,frontStep,hg]

theorem front_pair_bounded (g p f e : Nat)
    (hg : g≤1) (hp : p≤18) (hf : f≤18) (he : e≤1) :
    (frontPairStep g p f e).1≤18 ∧ (frontPairStep g p f e).2≤18 := by
  have hc : (f+e)/10≤1 := by omega
  refine ⟨?_,?_⟩
  · rw [front_pair_near]
    exact front_step_bounded g p ((f+e)/10) hg hp hc
  · simp only [frontPairStep]
    split
    · split <;> dsimp only <;> omega
    · dsimp only
      omega

#print axioms front_pair_near
#print axioms front_pair_bounded
end X07AdaptiveZeros
