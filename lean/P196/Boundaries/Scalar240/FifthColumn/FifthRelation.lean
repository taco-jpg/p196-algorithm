import P196.Boundaries.Scalar240.FourthColumn.FourthPhysical

/-! UNVERIFIED RESEARCH DRAFT, excluded from the canonical build.
One additional shared inner coefficient. No finite census or cap witness
is asserted. FifthEdgeObligation and FifthCapsObligation below are
unproved propositions, not axioms or accepted certificates. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Source suffix [w,y,z,x,scalar t], target [ww,yy,zz,xx,scalar next].
The inlet b belongs to the complete omitted source prefix. -/
def FifthStep (t w y z x ww yy zz xx : Nat) : Prop :=
  w≤18 ∧ y≤18 ∧ z≤18 ∧ x≤18 ∧
  ww≤18 ∧ yy≤18 ∧ zz≤18 ∧ xx≤18 ∧ ∃ b, b≤1 ∧
    let a := (w+b)/10
    let l := (y+a)/10
    let m := (z+l)/10
    let h := (x+scalarCarry t)/10
    let k := (z+h)/10
    let j := (y+k)/10
    let f := (x+m)/10
    if t%2=1 then
      f=scalarCarry t ∧
      xx=(x+m)%10+(x+scalarCarry t)%10 ∧
      zz=(z+l)%10+(z+h)%10 ∧
      yy=(y+a)%10+(y+k)%10 ∧
      ww=(w+b)%10+(w+j)%10
    else if t%4=0 then
      xx=(scalar t+f)%10+(x+scalarCarry t)%10 ∧
      zz=(x+m)%10+(z+h)%10 ∧
      yy=(z+l)%10+(y+k)%10 ∧
      ww=(y+a)%10+(w+j)%10
    else
      (scalar t+f)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
      xx=(x+m)%10+(z+h)%10 ∧
      zz=(z+l)%10+(y+k)%10 ∧
      yy=(y+a)%10+(w+j)%10 ∧
      ∃ v d, v≤18 ∧ d≤1 ∧ b=(v+d)/10 ∧
        ww=(w+b)%10+(v+(w+j)/10)%10

/-- Projection uses the SAME w and b, including the stationary witness.
This proof term is a draft until the coordinated gate accepts it. -/
theorem fifthStep_fourth (t w y z x ww yy zz xx : Nat)
    (hr : FifthStep t w y z x ww yy zz xx) :
    FourthStep t y z x yy zz xx := by
  rcases hr with ⟨hw,hy,hz,hx,hww,hyy,hzz,hxx,b,hb,hr⟩
  refine ⟨hy,hz,hx,hyy,hzz,hxx,(w+b)/10,by omega,?_⟩
  dsimp only at hr ⊢
  by_cases ho : t%2=1
  · simp only [ho,↓reduceIte] at hr ⊢
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1⟩
  · by_cases hm : t%4=0
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      exact ⟨hr.1,hr.2.1,hr.2.2.1⟩
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      exact ⟨hr.1,hr.2.1,hr.2.2.1,w,b,hw,hb,rfl,hr.2.2.2.1⟩

def fifthDigit (width : Nat) (src : List Nat) : Nat :=
  src.getD (width-5) 0

/-- Exact missing physical statement; this definition supplies no proof.
The actual width-five outer boundary must use the fixed W20 predecessor
and the complete original high-exit equation. -/
def FifthEdgeObligation : Prop :=
  ∀ (width t : Nat) (src dst : List Nat),
    5≤width → t<240 → edgeB width t src dst=true →
    tailDigit width src=scalar t →
    tailDigit width dst=scalar ((t+1)%240) →
    (t%2=1 → tailLow width t src=scalarCarry t) →
    FifthStep t
      (fifthDigit width src) (fourthDigit width src)
      (thirdDigit width src) (penultDigit width src)
      (fifthDigit width dst) (fourthDigit width dst)
      (thirdDigit width dst) (penultDigit width dst)

/-- Desired actual-cycle adapter, still unproved. The full original
capsB premise and true time-239 to time-0 edge remain explicit. -/
def FifthCapsObligation : Prop :=
  ∀ (width : Nat) (rows : List (List Nat)),
    5≤width → capsB width rows=true → ∀ (t : Nat), t<240 →
    FifthStep t
      (fifthDigit width (rows.getD t []))
      (fourthDigit width (rows.getD t []))
      (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))
      (fifthDigit width (rows.getD ((t+1)%240) []))
      (fourthDigit width (rows.getD ((t+1)%240) []))
      (thirdDigit width (rows.getD ((t+1)%240) []))
      (penultDigit width (rows.getD ((t+1)%240) []))

#print axioms fifthStep_fourth
end W20ScalarT240
