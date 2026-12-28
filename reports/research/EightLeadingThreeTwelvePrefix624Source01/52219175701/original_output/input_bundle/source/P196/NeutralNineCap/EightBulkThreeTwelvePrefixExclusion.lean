import P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion

/-!
SOURCE ONLY, UNCOMPILED.
A SAME positive304*k return of width at least four cannot have phase8
first coefficient3 or12 together with actual third/fourth coefficients18.
The second coefficient is unrestricted; its bound comes from the actual row.

The actual even8 edge gives phase9 [3,x,x+6,18], with3<=x<=8.
The correlated Crop11 and Crop13 ports leave x=4,6,7. These three actual
phase9 rows are the already accepted PrefixClock continuations, whose
exact arithmetic is imported below. No interval occurrence, surrogate
return, independent carry, width census, or runtime input union is used.
-/
namespace NeutralNineCap.EightBulkThreeTwelvePrefixExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingThreeTwelveTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace))

macro "existingThreeTwelveActualTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.actual_prefix_trace))

macro "existingThreeTwelveBits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.high_bits))

macro "existingThreeTwelveLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.low))

macro "existingThreeTwelveHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.high))

macro "existingThreeTwelveStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.step))

macro "existingThreeTwelveLeftLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.left_low))

macro "existingThreeTwelveEvenBulk" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.PrefixTrace.even_bulk))

macro "existingThreeTwelve_step_3_4_9" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_9))

macro "existingThreeTwelve_step_3_4_10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_10))

macro "existingThreeTwelve_step_3_4_11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_11))

macro "existingThreeTwelve_step_3_4_12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_12))

macro "existingThreeTwelve_step_3_4_13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_13))

macro "existingThreeTwelve_step_3_4_14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_4_14))

macro "existingThreeTwelve_step_3_10_9" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_9))

macro "existingThreeTwelve_step_3_10_10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_10))

macro "existingThreeTwelve_step_3_10_11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_11))

macro "existingThreeTwelve_step_3_10_12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_12))

macro "existingThreeTwelve_step_3_10_13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_13))

macro "existingThreeTwelve_step_3_10_14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_10_14))

macro "existingThreeTwelve_step_3_12_9" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_9))

macro "existingThreeTwelve_step_3_12_10" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_10))

macro "existingThreeTwelve_step_3_12_11" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_11))

macro "existingThreeTwelve_step_3_12_12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_12))

macro "existingThreeTwelve_step_3_12_13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_13))

macro "existingThreeTwelve_step_3_12_14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion
    `NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.step_3_12_14))

macro "existingThreeTwelveCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

private abbrev Quad := Nat × Nat × Nat × Nat

private def prefix (A : Nat → Nat → Nat) (u : Nat) : Quad :=
  (A u 8,A u 9,A u 10,A u 11)

private def secondHigh (q : Quad) (t : Nat) : Nat :=
  (q.2.1+(q.2.2.1+(q.2.2.2+t)/10)/10)/10

private def nextQuad (u : Nat) (q : Quad) (t : Nat) : Quad :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  let l0 := u%2
  let l1 := (a+l0)/10
  let l2 := (b+l1)/10
  let l3 := (c+l2)/10
  let h3 := (d+t)/10
  let h2 := (c+h3)/10
  let h1 := (b+h2)/10
  let h0 := (a+h1)/10
  if u%2=0 then
    ((a+l0)%10+(0+h0)%10,
     (b+l1)%10+(a+h1)%10,
     (c+l2)%10+(b+h2)%10,
     (d+l3)%10+(c+h3)%10)
  else
    ((a+l0)%10+(a+h1)%10,
     (b+l1)%10+(b+h2)%10,
     (c+l2)%10+(c+h3)%10,
     (d+l3)%10+(d+t)%10)

private def Port9 (q : Quad) (t : Nat) : Prop :=
  (q.1<=3 ∧ secondHigh q t=0) ∨
  (4<=q.1 ∧ q.1<=7 ∧ secondHigh q t=1)

private def Port11 (q : Quad) (t : Nat) : Prop :=
  (q.1=1 ∧ secondHigh q t=0) ∨
  (q.1=3 ∧ secondHigh q t=0) ∨
  (q.1=5 ∧ secondHigh q t=1) ∨
  (q.1=7 ∧ secondHigh q t=1)

private def Port13 (q : Quad) (t : Nat) : Prop :=
  (q.1=3 ∧ secondHigh q t=0) ∨
  (q.1=7 ∧ secondHigh q t=1)

private def Shape9 (q : Quad) : Prop :=
  q.1=3 ∧ 3<=q.2.1 ∧ q.2.1<=8 ∧
    q.2.2.1=q.2.1+6 ∧ q.2.2.2=18

private theorem row9_shape_certificate :
    ∀ (large : Bool) (b : Fin 19) (s t : Fin 2),
      let q := nextQuad 8 ((if large then 12 else 3),b.val,18,18) s.val
      Port9 q t.val → Shape9 q := by
  decide

private theorem row9_filter_certificate :
    ∀ (x : Fin 6) (t9 t10 t11 t12 t13 : Fin 2),
      let q9 : Quad := (3,x.val+3,(x.val+3)+6,18)
      let q10 := nextQuad 9 q9 t9.val
      let q11 := nextQuad 10 q10 t10.val
      let q12 := nextQuad 11 q11 t11.val
      let q13 := nextQuad 12 q12 t12.val
      Port11 q11 t11.val → Port13 q13 t13.val →
        x.val+3=4 ∨ x.val+3=6 ∨ x.val+3=7 := by
  decide

private theorem row9_shape_of_bounds
    (a b s t : Nat) (hb : b<=18) (hs : s<=1) (ht : t<=1)
    (ha : a=3 ∨ a=12)
    (hp : Port9 (nextQuad 8 (a,b,18,18) s) t) :
    Shape9 (nextQuad 8 (a,b,18,18) s) := by
  let bf : Fin 19 := ⟨b,by omega⟩
  let sf : Fin 2 := ⟨s,by omega⟩
  let tf : Fin 2 := ⟨t,by omega⟩
  rcases ha with rfl | rfl
  · exact row9_shape_certificate false bf sf tf hp
  · exact row9_shape_certificate true bf sf tf hp

private theorem actual_second_high
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (u : Nat) :
    H u 9=secondHigh (prefix A u) (H u 12) := by
  have h11 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 11 (by decide) (by decide)
  have h10 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 10 (by decide) (by decide)
  have h9 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 9 (by decide) (by decide)
  simpa only [secondHigh,prefix,h11,h10] using h9

private theorem actual_quad_step
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (u : Nat) (hu0 : 8<=u) (hu1 : u<=14) :
    prefix A (u+1)=nextQuad u (prefix A u) (H u 12) := by
  have l8 : L u 8=u%2 :=
    (existingThreeTwelveLeftLow (A:=A) (L:=L) (H:=H) tr) u hu0 hu1
  have l9 := (existingThreeTwelveLow (A:=A) (L:=L) (H:=H) tr) u 8 (by decide) (by decide)
  have l10 := (existingThreeTwelveLow (A:=A) (L:=L) (H:=H) tr) u 9 (by decide) (by decide)
  have l11 := (existingThreeTwelveLow (A:=A) (L:=L) (H:=H) tr) u 10 (by decide) (by decide)
  change L u 9=(A u 8+L u 8)/10 at l9
  change L u 10=(A u 9+L u 9)/10 at l10
  change L u 11=(A u 10+L u 10)/10 at l11
  simp only [l8] at l9
  simp only [l9] at l10
  simp only [l10] at l11
  have h11 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 11 (by decide) (by decide)
  have h10 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 10 (by decide) (by decide)
  have h9 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 9 (by decide) (by decide)
  have h8 := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) u 8 (by decide) (by decide)
  change H u 11=(A u 11+H u 12)/10 at h11
  change H u 10=(A u 10+H u 11)/10 at h10
  change H u 9=(A u 9+H u 10)/10 at h9
  change H u 8=(A u 8+H u 9)/10 at h8
  simp only [h11] at h10
  simp only [h10] at h9
  simp only [h9] at h8
  have s8 := (existingThreeTwelveStep (A:=A) (L:=L) (H:=H) tr) u hu0 hu1 8 (by decide) (by decide)
  have s9 := (existingThreeTwelveStep (A:=A) (L:=L) (H:=H) tr) u hu0 hu1 9 (by decide) (by decide)
  have s10 := (existingThreeTwelveStep (A:=A) (L:=L) (H:=H) tr) u hu0 hu1 10 (by decide) (by decide)
  have s11 := (existingThreeTwelveStep (A:=A) (L:=L) (H:=H) tr) u hu0 hu1 11 (by decide) (by decide)
  simp only [l8,l9,l10,l11,h8,h9,h10,h11] at s8 s9 s10 s11
  by_cases hp : u%2=0
  · have clocks : u=8 ∨ u=10 ∨ u=12 ∨ u=14 := by omega
    have bulk : A u 7=0 := (existingThreeTwelveEvenBulk (A:=A) (L:=L) (H:=H) tr) u clocks
    simp only [hp,ite_true,bulk,Nat.zero_add] at s8 s9 s10 s11
    apply Prod.ext
    · simpa only [prefix,nextQuad,hp,ite_true,Nat.zero_add] using s8
    · apply Prod.ext
      · simpa only [prefix,nextQuad,hp,ite_true,Nat.zero_add] using s9
      · apply Prod.ext
        · simpa only [prefix,nextQuad,hp,ite_true,Nat.zero_add] using s10
        · simpa only [prefix,nextQuad,hp,ite_true,Nat.zero_add] using s11
  · simp only [hp,ite_false] at s8 s9 s10 s11
    apply Prod.ext
    · simpa only [prefix,nextQuad,hp,ite_false] using s8
    · apply Prod.ext
      · simpa only [prefix,nextQuad,hp,ite_false] using s9
      · apply Prod.ext
        · simpa only [prefix,nextQuad,hp,ite_false] using s10
        · simpa only [prefix,nextQuad,hp,ite_false] using s11

private theorem actual_row9_filter
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (shape : Shape9 (prefix A 9))
    (p11 : Port11 (prefix A 11) (H 11 12))
    (p13 : Port13 (prefix A 13) (H 13 12)) :
    A 9 9=4 ∨ A 9 9=6 ∨ A 9 9=7 := by
  rcases shape with ⟨ha,hlo,hhi,hc,hd⟩
  change A 9 8=3 at ha
  change 3<=A 9 9 at hlo
  change A 9 9<=8 at hhi
  change A 9 10=A 9 9+6 at hc
  change A 9 11=18 at hd
  let xf : Fin 6 := ⟨A 9 9-3,by omega⟩
  let t9 : Fin 2 := ⟨H 9 12,by have hb := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 9 12; omega⟩
  let t10 : Fin 2 := ⟨H 10 12,by have hb := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 10 12; omega⟩
  let t11 : Fin 2 := ⟨H 11 12,by have hb := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 11 12; omega⟩
  let t12 : Fin 2 := ⟨H 12 12,by have hb := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 12 12; omega⟩
  let t13 : Fin 2 := ⟨H 13 12,by have hb := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 13 12; omega⟩
  have xeq : xf.val+3=A 9 9 := by dsimp only [xf]; omega
  let q9 : Quad := (3,xf.val+3,(xf.val+3)+6,18)
  let q10 := nextQuad 9 q9 t9.val
  let q11 := nextQuad 10 q10 t10.val
  let q12 := nextQuad 11 q11 t11.val
  let q13 := nextQuad 12 q12 t12.val
  have e9 : prefix A 9=q9 := by
    simp only [prefix,q9,ha,hc,hd,xeq]
  have e10 : prefix A 10=q10 := by
    calc
      prefix A 10=nextQuad 9 (prefix A 9) (H 9 12) :=
        actual_quad_step A L H tr 9 (by decide) (by decide)
      _=q10 := by rw [e9]; rfl
  have e11 : prefix A 11=q11 := by
    calc
      prefix A 11=nextQuad 10 (prefix A 10) (H 10 12) :=
        actual_quad_step A L H tr 10 (by decide) (by decide)
      _=q11 := by rw [e10]; rfl
  have e12 : prefix A 12=q12 := by
    calc
      prefix A 12=nextQuad 11 (prefix A 11) (H 11 12) :=
        actual_quad_step A L H tr 11 (by decide) (by decide)
      _=q12 := by rw [e11]; rfl
  have e13 : prefix A 13=q13 := by
    calc
      prefix A 13=nextQuad 12 (prefix A 12) (H 12 12) :=
        actual_quad_step A L H tr 12 (by decide) (by decide)
      _=q13 := by rw [e12]; rfl
  have p11' : Port11 q11 t11.val := by rw [←e11]; exact p11
  have p13' : Port13 q13 t13.val := by rw [←e13]; exact p13
  have choices := row9_filter_certificate xf t9 t10 t11 t12 t13 p11' p13'
  change xf.val+3=4 ∨ xf.val+3=6 ∨ xf.val+3=7 at choices
  omega

private theorem row9_4_port_zero
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (a : A 9 8=3) (b : A 9 9=4)
    (c : A 9 10=10) (d : A 9 11=18) :
    H 15 9=0 := by
  have row10 := existingThreeTwelve_step_3_10_9
    A L H tr a b c d
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := existingThreeTwelve_step_3_10_10
    A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := existingThreeTwelve_step_3_10_11
    A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2,r12_3⟩
  have row13 := existingThreeTwelve_step_3_10_12
    A L H tr r12_0 r12_1 r12_2 r12_3
  rcases row13 with ⟨r13_0,r13_1,r13_2,r13_3⟩
  have row14 := existingThreeTwelve_step_3_10_13
    A L H tr r13_0 r13_1 r13_2 r13_3
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := existingThreeTwelve_step_3_10_14
    A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1,r15_2,r15_3⟩
  have h10 : H 15 10=0 := by
    have eqn := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) 15 10 (by decide) (by decide)
    change H 15 10=(A 15 10+H 15 11)/10 at eqn
    have bit := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 15 11
    omega
  have eqn := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) 15 9 (by decide) (by decide)
  change H 15 9=(A 15 9+H 15 10)/10 at eqn
  omega

private theorem row9_6_port_zero
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (a : A 9 8=3) (b : A 9 9=6)
    (c : A 9 10=12) (d : A 9 11=18) :
    H 15 9=0 := by
  have row10 := existingThreeTwelve_step_3_12_9
    A L H tr a b c d
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := existingThreeTwelve_step_3_12_10
    A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := existingThreeTwelve_step_3_12_11
    A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2⟩
  have row13 := existingThreeTwelve_step_3_12_12
    A L H tr r12_0 r12_1 r12_2
  rcases row13 with ⟨r13_0,r13_1,r13_2⟩
  have row14 := existingThreeTwelve_step_3_12_13
    A L H tr r13_0 r13_1 r13_2
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := existingThreeTwelve_step_3_12_14
    A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have eqn := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) 15 9 (by decide) (by decide)
  change H 15 9=(A 15 9+H 15 10)/10 at eqn
  have bit := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 15 10
  omega

private theorem row9_7_port_zero
    (A L H : Nat → Nat → Nat) (tr : existingThreeTwelveTrace A L H)
    (a : A 9 8=3) (b : A 9 9=7)
    (c : A 9 10=13) (d : A 9 11=18) :
    H 15 9=0 := by
  have row10 := existingThreeTwelve_step_3_4_9
    A L H tr a b c d
  rcases row10 with ⟨r10_0,r10_1,r10_2,r10_3,r10_4⟩
  have row11 := existingThreeTwelve_step_3_4_10
    A L H tr r10_0 r10_1 r10_2 r10_3 r10_4
  rcases row11 with ⟨r11_0,r11_1,r11_2,r11_3,r11_4⟩
  have row12 := existingThreeTwelve_step_3_4_11
    A L H tr r11_0 r11_1 r11_2 r11_3 r11_4
  rcases row12 with ⟨r12_0,r12_1,r12_2⟩
  have row13 := existingThreeTwelve_step_3_4_12
    A L H tr r12_0 r12_1 r12_2
  rcases row13 with ⟨r13_0,r13_1,r13_2⟩
  have row14 := existingThreeTwelve_step_3_4_13
    A L H tr r13_0 r13_1 r13_2
  rcases row14 with ⟨r14_0,r14_1,r14_2,r14_3⟩
  have row15 := existingThreeTwelve_step_3_4_14
    A L H tr r14_0 r14_1 r14_2 r14_3
  rcases row15 with ⟨r15_0,r15_1⟩
  have eqn := (existingThreeTwelveHigh (A:=A) (L:=L) (H:=H) tr) 15 9 (by decide) (by decide)
  change H 15 9=(A 15 9+H 15 10)/10 at eqn
  have bit := (existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 15 10
  omega

/-- A necessary exclusion on one SAME actual return. The second cap
coefficient is not prescribed. Current-cell indices stop at11; the
actual successor scan12 may be terminal when the width is four. -/
theorem returning_phase_eight_three_or_twelve_eighteen_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 4<=(R 0).length)
    (hleading : cell (fullRow k R 8) 8=3 ∨ cell (fullRow k R 8) 8=12)
    (hfirst : cell (fullRow k R 8) 10=18)
    (hsecond : cell (fullRow k R 8) 11=18) : False := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : existingThreeTwelveTrace A L H :=
    existingThreeTwelveActualTrace k R hk h hw
  have leading : A 8 8=3 ∨ A 8 8=12 := hleading
  have first : A 8 10=18 := hfirst
  have second : A 8 11=18 := hsecond
  have bb : A 8 9<=18 :=
    existingThreeTwelveCellBound (fullRow k R 8)
      (existingLocalColumnEdge k R hk h 8).1 9
  have range := returning_phase_eight_first_cap_range k R hk h (by omega)
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have p9 : Port9 (prefix A 9) (H 9 12) := by
    unfold Port9
    rw [←actual_second_high A L H tr 9]
    exact range.2
  have p11 : Port11 (prefix A 11) (H 11 12) := by
    unfold Port11
    rw [←actual_second_high A L H tr 11]
    exact crop.2.2.2.2.2
  have p13 : Port13 (prefix A 13) (H 13 12) := by
    unfold Port13
    rw [←actual_second_high A L H tr 13]
    exact crop.2.2.2.1
  have initial : prefix A 8=(A 8 8,A 8 9,18,18) := by
    simp only [prefix,first,second]
  have row9 :
      prefix A 9=nextQuad 8 (A 8 8,A 8 9,18,18) (H 8 12) := by
    simpa only [initial] using
      actual_quad_step A L H tr 8 (by decide) (by decide)
  have port : Port9 (nextQuad 8 (A 8 8,A 8 9,18,18) (H 8 12)) (H 9 12) := by
    rw [←row9]
    exact p9
  have shape := row9_shape_of_bounds (A 8 8) (A 8 9) (H 8 12) (H 9 12)
    bb ((existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 8 12)
    ((existingThreeTwelveBits (A:=A) (L:=L) (H:=H) tr) 9 12) leading port
  rw [←row9] at shape
  have choices := actual_row9_filter A L H tr shape p11 p13
  rcases shape with ⟨ha,_hlo,_hhi,hc,hd⟩
  change A 9 8=3 at ha
  change A 9 10=A 9 9+6 at hc
  change A 9 11=18 at hd
  have final_high : H 15 9=1 := crop.2.1
  rcases choices with four | six | seven
  · have zero := row9_4_port_zero A L H tr ha four (by omega) hd
    omega
  · have zero := row9_6_port_zero A L H tr ha six (by omega) hd
    omega
  · have zero := row9_7_port_zero A L H tr ha seven (by omega) hd
    omega

#print axioms returning_phase_eight_three_or_twelve_eighteen_pair_impossible
end NeutralNineCap.EightBulkThreeTwelvePrefixExclusion
