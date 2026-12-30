import P196.Boundaries.Scalar240.FifthColumn.FifthRelation

namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

def fifthCode (w y z x : Nat) : Nat := 6859*x+361*z+19*y+w

def fifthNext (t w y z x b : Nat) : List Nat :=
  let a := (w+b)/10
  let l := (y+a)/10
  let m := (z+l)/10
  let h := (x+scalarCarry t)/10
  let k := (z+h)/10
  let j := (y+k)/10
  let f := (x+m)/10
  if t%2=1 then
    if f=scalarCarry t then
      [fifthCode ((w+b)%10+(w+j)%10) ((y+a)%10+(y+k)%10)
        ((z+l)%10+(z+h)%10) ((x+m)%10+(x+scalarCarry t)%10)]
    else []
  else if t%4=0 then
    [fifthCode ((y+a)%10+(w+j)%10) ((z+l)%10+(y+k)%10)
      ((x+m)%10+(z+h)%10) ((scalar t+f)%10+(x+scalarCarry t)%10)]
  else if (scalar t+f)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) then
    (List.range 10).map fun r =>
      fifthCode ((w+b)%10+r) ((y+a)%10+(w+j)%10)
        ((z+l)%10+(y+k)%10) ((x+m)%10+(z+h)%10)
  else []

def fifthSuccessors (t w y z x : Nat) : List Nat :=
  (List.range 2).flatMap (fifthNext t w y z x)

theorem fifthStep_mem_successors (t w y z x ww yy zz xx : Nat)
    (hr : FifthStep t w y z x ww yy zz xx) :
    fifthCode ww yy zz xx ∈ fifthSuccessors t w y z x := by
  rcases hr with ⟨hw,hy,hz,hx,hww,hyy,hzz,hxx,b,hb,hr⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  unfold fifthNext
  dsimp only at hr ⊢
  by_cases ho : t%2=1
  · simp only [ho,↓reduceIte] at hr ⊢
    rcases hr with ⟨hf,hx',hz',hy',hw'⟩
    simp only [hf,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,hx',hz',hy',hw']
  · by_cases hm : t%4=0
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      rcases hr with ⟨hx',hz',hy',hw'⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,hx',hz',hy',hw']
    · simp only [ho,hm,↓reduceIte] at hr ⊢
      rcases hr with ⟨hg,hx',hz',hy',v,d,hv,hd,hbd,hw'⟩
      simp only [hg,↓reduceIte]
      apply List.mem_map.mpr
      refine ⟨(v+(w+(y+(z+(x+scalarCarry t)/10)/10)/10)/10)%10,
        List.mem_range.mpr (by omega),?_⟩
      simp only [hx',hz',hy',hw']

theorem fifthStep_mod12 (t w y z x ww yy zz xx : Nat)
    (h : FifthStep t w y z x ww yy zz xx) :
    FifthStep (t%12) w y z x ww yy zz xx := by
  have h2 : t%12%2=t%2 := by omega
  have h4 : t%12%4=t%4 := by omega
  have h6 : t%12%6=t%6 := by omega
  have hn : ((t%12+1)%240)%6=((t+1)%240)%6 := by omega
  simpa only [FifthStep,scalarCarry,scalar,h2,h4,h6,hn] using h

#print axioms fifthStep_mem_successors
#print axioms fifthStep_mod12
end W20ScalarT240
