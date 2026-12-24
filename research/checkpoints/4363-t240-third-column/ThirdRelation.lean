import Penult

/-! Research-only third/penultimate relation. Its complete physical adapter is
an explicit outstanding obligation. The finite example below is only a
countermodel to inferring scalar peeling from this necessary local relation. -/
namespace W20ScalarT240
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

def ThirdStep (t z x zz xx : Nat) : Prop :=
  z≤18 ∧ x≤18 ∧ zz≤18 ∧ xx≤18 ∧ ∃ b, b≤1 ∧
    let a := (z+b)/10
    let h := (x+scalarCarry t)/10
    let l := (x+a)/10
    if t%2=1 then
      l=scalarCarry t ∧ xx=(x+a)%10+(x+scalarCarry t)%10 ∧
        zz=(z+b)%10+(z+h)%10
    else if t%4=0 then
      xx=(scalar t+l)%10+(x+scalarCarry t)%10 ∧
        zz=(x+a)%10+(z+h)%10
    else
      (scalar t+l)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
      xx=(x+a)%10+(z+h)%10 ∧
      ∃ v d, v≤18 ∧ d≤1 ∧ b=(v+d)/10 ∧
        zz=(z+b)%10+(v+(z+h)/10)%10

def thirdB (t z x zz xx : Nat) : Bool :=
  decide (z≤18 ∧ x≤18 ∧ zz≤18 ∧ xx≤18) &&
  (List.range 2).any fun b =>
    let a := (z+b)/10
    let h := (x+scalarCarry t)/10
    let l := (x+a)/10
    if t%2=1 then
      decide (l=scalarCarry t ∧ xx=(x+a)%10+(x+scalarCarry t)%10 ∧
        zz=(z+b)%10+(z+h)%10)
    else if t%4=0 then
      decide (xx=(scalar t+l)%10+(x+scalarCarry t)%10 ∧
        zz=(x+a)%10+(z+h)%10)
    else
      decide ((scalar t+l)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
        xx=(x+a)%10+(z+h)%10) &&
      (List.range 19).any fun v => (List.range 2).any fun d =>
        decide (b=(v+d)/10 ∧ zz=(z+b)%10+(v+(z+h)/10)%10)

/-- The same source z and low inlet b supply the penultimate relation. -/
theorem thirdStep_penult (t z x zz xx : Nat) (h : ThirdStep t z x zz xx) :
    PenultStep t x xx := by
  rcases h with ⟨hz,hx,hzz,hxx,b,hb,h⟩
  refine ⟨hx,hxx,(z+b)/10,by omega,?_⟩
  dsimp only at h
  by_cases ho : t%2=1
  · simp only [ho,↓reduceIte] at h ⊢
    exact ⟨h.1,h.2.1⟩
  · by_cases hm : t%4=0
    · simp only [ho,hm,↓reduceIte] at h ⊢
      exact h.1
    · simp only [ho,hm,↓reduceIte] at h ⊢
      exact ⟨h.1,z,b,hz,hb,rfl,h.2.1⟩

theorem thirdB_of_step (t z x zz xx : Nat) (h : ThirdStep t z x zz xx) :
    thirdB t z x zz xx=true := by
  rcases h with ⟨hz,hx,hzz,hxx,b,hb,h⟩
  simp only [thirdB,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hz,hx,hzz,hxx⟩,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  dsimp only at h ⊢
  by_cases ho : t%2=1
  · simpa only [ho,↓reduceIte,decide_eq_true_eq] using h
  · by_cases hm : t%4=0
    · simpa only [ho,hm,↓reduceIte,decide_eq_true_eq] using h
    · simp only [ho,hm,↓reduceIte] at h ⊢
      rcases h with ⟨hs,hx,v,d,hv,hd,hb,hz⟩
      simp only [Bool.and_eq_true]
      refine ⟨by simpa only [decide_eq_true_eq] using And.intro hs hx,?_⟩
      apply List.any_eq_true.mpr
      refine ⟨v,List.mem_range.mpr (by omega),?_⟩
      apply List.any_eq_true.mpr
      exact ⟨d,List.mem_range.mpr (by omega),by
        simpa only [decide_eq_true_eq] using And.intro hb hz⟩

def coherentX : List Nat := [4,12,5,10,2,4,8,12,5,10,2,2]
def coherentZ : List Nat := [2,6,14,9,0,2,4,6,13,9,0,1]

/-- Concrete coherent TWO-column relaxation, including all240 indexed edges.
It is not a complete cap or an ordinary reverse-add orbit. -/
theorem coherent_pair_cycle_checked :
    ∀ t : Fin 240,
      thirdB t.val
        (coherentZ.getD (t.val%12) 0) (coherentX.getD (t.val%12) 0)
        (coherentZ.getD (((t.val+1)%240)%12) 0)
        (coherentX.getD (((t.val+1)%240)%12) 0)=true := by
  decide +kernel

theorem coherent_pair_not_scalar : coherentX.getD 0 0≠scalar 0 := by
  decide +kernel

#print axioms thirdStep_penult
#print axioms thirdB_of_step
#print axioms coherent_pair_cycle_checked
#print axioms coherent_pair_not_scalar
end W20ScalarT240
