import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseFivePredecessor

/-! Exact bounded arithmetic for the same earlier-column pullback.
The public bridge retains every input equality and actual inlet bound. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev EarlierSixEighteenSeventhPorts (j p a b : Nat) : Prop :=
  j∈[0,1,3,4,5,6,7,8,9,10,12,13,14,15,16,17] ∧
  (j=9 → p=1) ∧
  ((j=0 ∨ j=9 ∨ j=7 ∨ j=16) → a=1) ∧
  ((j=4 ∨ j=6 ∨ j=13 ∨ j=15) → a=0) ∧
  ((j=5 ∨ j=14) → a=0 → b=1)

private theorem earlier_seventh_finite :
    ∀ (j : Fin 19) (p a b c e k : Fin 2),
      let r := 8+(j.val+p.val)/10+(j.val+1)%10
      let s := (r+a.val)%10+(r+1)%10
      let n := 1+(s+b.val)/10+(s+1)%10
      let m := (n+c.val)%10+n%10
      let v := (13+(m+e.val)/10)%10+(m+1)%10
      (r+a.val)/10=1 →
      (n+c.val)/10=0 →
      PhaseFiveSixteenPredecessor 0 v k.val →
      EarlierSixEighteenSeventhPorts j.val p.val a.val b.val := by
  intro j p a b c e k
  have hjCases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 ∨ j.val=17 ∨ j.val=18 := by
    have hh := j.isLt
    omega
  have hpCases : p.val=0 ∨ p.val=1 := by
    have hh := p.isLt
    omega
  have haCases : a.val=0 ∨ a.val=1 := by
    have hh := a.isLt
    omega
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  have hcCases : c.val=0 ∨ c.val=1 := by
    have hh := c.isLt
    omega
  have heCases : e.val=0 ∨ e.val=1 := by
    have hh := e.isLt
    omega
  have hkCases : k.val=0 ∨ k.val=1 := by
    have hh := k.isLt
    omega
  rcases hjCases with hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj|hj <;>
  rcases hpCases with hp|hp <;>
  rcases haCases with ha|ha <;>
  rcases hbCases with hb|hb <;>
  rcases hcCases with hc|hc <;>
  rcases heCases with he|he <;>
  rcases hkCases with hk|hk <;>
  simp_all [PhaseFiveSixteenPredecessor,EarlierSixEighteenSeventhPorts]

theorem earlier_six_eighteen_seventh_numeric
    (j p r a s b n c m e v k : Nat)
    (hj : j≤18) (hp : p≤1) (ha : a≤1) (hb : b≤1)
    (hc : c≤1) (he : e≤1) (hk : k≤1)
    (hr : r=8+(j+p)/10+(j+1)%10)
    (hin : (r+a)/10=1)
    (hs : s=(r+a)%10+(r+1)%10)
    (hn : n=1+(s+b)/10+(s+1)%10)
    (hzero : (n+c)/10=0)
    (hm : m=(n+c)%10+n%10)
    (hv : v=(13+(m+e)/10)%10+(m+1)%10)
    (hd : PhaseFiveSixteenPredecessor 0 v k) :
    EarlierSixEighteenSeventhPorts j p a b := by
  subst r
  subst s
  subst n
  subst m
  subst v
  exact earlier_seventh_finite ⟨j,by omega⟩ ⟨p,by omega⟩
    ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨e,by omega⟩
    ⟨k,by omega⟩ hin hzero hd

#print axioms earlier_six_eighteen_seventh_numeric
end UniformCapLeftTailDynamics

