import P196.Boundaries.Scalar240.ThirdColumn.ThirdRelation

/-! One further physical column of the original W20/T240 relation.
Draft pending the team's single compiler/replay gate. This is a necessary
local projection; no cap or shortened temporal period is asserted. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

def FourthStep (t y z x yy zz xx : Nat) : Prop :=
  y≤18 ∧ z≤18 ∧ x≤18 ∧ yy≤18 ∧ zz≤18 ∧ xx≤18 ∧ ∃ b, b≤1 ∧
    let a := (y+b)/10
    let l := (z+a)/10
    let h := (x+scalarCarry t)/10
    let k := (z+h)/10
    let f := (x+l)/10
    if t%2=1 then
      f=scalarCarry t ∧ xx=(x+l)%10+(x+scalarCarry t)%10 ∧
        zz=(z+a)%10+(z+h)%10 ∧ yy=(y+b)%10+(y+k)%10
    else if t%4=0 then
      xx=(scalar t+f)%10+(x+scalarCarry t)%10 ∧
        zz=(x+l)%10+(z+h)%10 ∧ yy=(z+a)%10+(y+k)%10
    else
      (scalar t+f)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
      xx=(x+l)%10+(z+h)%10 ∧ zz=(z+a)%10+(y+k)%10 ∧
      ∃ v d, v≤18 ∧ d≤1 ∧ b=(v+d)/10 ∧
        yy=(y+b)%10+(v+(y+k)/10)%10

/-- Bounded quantifier duals retain the core computable Fin-forall decider. -/
def fourthB (t y z x yy zz xx : Nat) : Bool :=
  decide (y≤18 ∧ z≤18 ∧ x≤18 ∧ yy≤18 ∧ zz≤18 ∧ xx≤18 ∧ ¬ ∀ b : Fin 2, ¬
    (let a := (y+b.val)/10
     let l := (z+a)/10
     let h := (x+scalarCarry t)/10
     let k := (z+h)/10
     let f := (x+l)/10
     if t%2=1 then
       f=scalarCarry t ∧ xx=(x+l)%10+(x+scalarCarry t)%10 ∧
         zz=(z+a)%10+(z+h)%10 ∧ yy=(y+b.val)%10+(y+k)%10
     else if t%4=0 then
       xx=(scalar t+f)%10+(x+scalarCarry t)%10 ∧
         zz=(x+l)%10+(z+h)%10 ∧ yy=(z+a)%10+(y+k)%10
     else
       (scalar t+f)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
       xx=(x+l)%10+(z+h)%10 ∧ zz=(z+a)%10+(y+k)%10 ∧
       ¬ ∀ v : Fin 19, ∀ d : Fin 2, ¬
         (b.val=(v.val+d.val)/10 ∧ yy=(y+b.val)%10+(v.val+(y+k)/10)%10)))

/-- The same physical y and inlet b supply the existing third-column relation. -/
theorem fourthStep_third (t y z x yy zz xx : Nat)
    (hr : FourthStep t y z x yy zz xx) : ThirdStep t z x zz xx := by
  rcases hr with ⟨hy,hz,hx,hyy,hzz,hxx,b,hb,hr⟩
  refine ⟨hz,hx,hzz,hxx,(y+b)/10,by omega,?_⟩
  dsimp only at hr ⊢
  by_cases ho : t%2=1
  · simp only [ho,↓reduceIte] at hr ⊢
    exact ⟨hr.1,hr.2.1,hr.2.2.1⟩
  · by_cases hm : t%4=0
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      exact ⟨hr.1,hr.2.1⟩
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      exact ⟨hr.1,hr.2.1,y,b,hy,hb,rfl,hr.2.2.1⟩

theorem fourthB_of_step (t y z x yy zz xx : Nat)
    (hr : FourthStep t y z x yy zz xx) :
    fourthB t y z x yy zz xx=true := by
  rcases hr with ⟨hy,hz,hx,hyy,hzz,hxx,b,hb,hr⟩
  simp only [fourthB,decide_eq_true_eq]
  refine ⟨hy,hz,hx,hyy,hzz,hxx,?_⟩
  intro hnone
  apply hnone ⟨b,by omega⟩
  dsimp only at hr ⊢
  by_cases ho : t%2=1
  · simpa only [ho,↓reduceIte] using hr
  · by_cases hm : t%4=0
    · simpa only [ho,hm,↓reduceIte] using hr
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      rcases hr with ⟨hs,hx,hz,v,d,hv,hd,hb,hy⟩
      refine ⟨hs,hx,hz,?_⟩
      intro hno
      exact hno ⟨v,by omega⟩ ⟨d,by omega⟩ ⟨hb,hy⟩

#print axioms fourthStep_third
#print axioms fourthB_of_step
end W20ScalarT240

