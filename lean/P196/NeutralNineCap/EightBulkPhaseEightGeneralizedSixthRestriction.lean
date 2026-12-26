import P196.NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction

/-!
Necessary generalized sixth-cell restrictions for the SAME third Phase8
family. The fifth cell is supplied by FifthProfile and is not restricted
to 1 and 10. All displayed carries are actual scans of the same history.
The late projection reuses the pending FifthCell crop15/terminal16--18
supplier through ExceptionalSixth.actual_last15. Old 1/10 branches reuse
the existing ExceptionalSixth scalar theorem. No experiment is rerun.
No row realization, return exclusion, compiled object, or expanded
accepted input is asserted. This source is uncompiled.
-/
namespace NeutralNineCap.EightBulkPhaseEightGeneralizedSixthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightNineSuffixBridge
open NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
open NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingGeneralizedLast15" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction
    `NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction.actual_last15))

macro "existingGeneralizedReferenceScalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction
    `NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction.exceptional_reference_scalar))

/-- Necessary projection, without a claim that these choices occur. -/
def GeneralizedSixthCover (z q : Nat) : Prop :=
  (z=1 ∧ (q=9 ∨ q=18)) ∨
  (z=10 ∧ q=18) ∨
  (z=2 ∧ (q=2 ∨ q=3 ∨ q=7 ∨ q=8 ∨ q=9 ∨
    q=11 ∨ q=12 ∨ q=16 ∨ q=17 ∨ q=18)) ∨
  (z=11 ∧ (q=2 ∨ q=3 ∨ q=7 ∨ q=8 ∨
    q=11 ∨ q=12 ∨ q=16 ∨ q=17 ∨ q=18)) ∨
  (z=3 ∧ (q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨
    q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=15)) ∨
  (z=12 ∧ (q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=9 ∨
    q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=15))

/-- f is the Phase9 carry at N-4, J the Phase10 carry at N-4,
l the Phase11 carry at N-3, and E the Phase13 carry at N-2. -/
def GeneralizedSixthProfile (z q delta d y g f J l E : Nat) : Prop :=
  GeneralizedSixthCover z q ∧
  d=(q+delta)/10 ∧
  y=(z+d)%10+(q+z/10)%10 ∧
  f=(y+g)/10 ∧
  ((z=2 ∨ z=11) → l=f ∧ E+f=1) ∧
  ((z=3 ∨ z=12) → f=0 ∧ E=0 ∧ (J=0 → l=1))

private def StartingClass (z v f : Nat) : Prop :=
  ((z=1 ∨ z=10) ∧ v=7 ∧ f=1) ∨
  ((z=2 ∨ z=11) ∧ v=8) ∨
  ((z=3 ∨ z=12) ∧ v=9 ∧ f=0)

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

private theorem starting_class
    (a b z d e v f t s : Nat) (hd : d≤1)
    (ha : a=6 ∨ a=15) (hb : b=5 ∨ b=14)
    (hp : FifthProfile a b z d e v f t s) :
    StartingClass z v f ∧ t=11 ∧ s=0 := by
  rcases hp with ⟨four,inlet,image,low9,late,cover⟩
  have pair : t=11 ∧ s=0 := by
    unfold FourthProfile at four
    rcases ha with ha | ha <;> omega
  have hz : z=1 ∨ z=10 ∨ z=2 ∨ z=11 ∨ z=3 ∨ z=12 := by
    unfold FifthCover at cover
    rcases ha with ha | ha <;> omega
  refine ⟨?_,pair.1,pair.2⟩
  unfold StartingClass
  rcases hz with hz | hz | hz | hz | hz | hz
  · have hv : v=7 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    have hf : f=1 := by unfold LateFiber at late; omega
    exact Or.inl ⟨Or.inl hz,hv,hf⟩
  · have hv : v=7 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    have hf : f=1 := by unfold LateFiber at late; omega
    exact Or.inl ⟨Or.inr hz,hv,hf⟩
  · have hv : v=8 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    exact Or.inr (Or.inl ⟨Or.inl hz,hv⟩)
  · have hv : v=8 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    exact Or.inr (Or.inl ⟨Or.inr hz,hv⟩)
  · have hv : v=9 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    have hf : f=0 := by unfold LateFiber at late; omega
    exact Or.inr (Or.inr ⟨Or.inl hz,hv,hf⟩)
  · have hv : v=9 := by
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    have hf : f=0 := by unfold LateFiber at late; omega
    exact Or.inr (Or.inr ⟨Or.inr hz,hv,hf⟩)

/-- Retain the late carry when 2*W+E reaches 10. -/
private theorem late_cut_projection
    (W E ell T : Nat) (hW : W≤7) (hE : E≤1) (hell : ell≤1)
    (heq : T=1+(2*W+E+ell)/10+(2*W+E)%10)
    (hT : T=2 ∨ T=4 ∨ T=6) :
    ((W=0 ∨ W=1 ∨ W=2) ∧ E=1) ∨
    ((W=5 ∨ W=6 ∨ W=7) ∧ E=0) := by
  by_cases hsmall : 2*W+E<10
  · by_cases hborder : 2*W+E=9
    · omega
    · have hcut : (2*W+E+ell)/10=0 := by omega
      have hm : (2*W+E)%10=2*W+E := Nat.mod_eq_of_lt hsmall
      omega
  · have hcut : (2*W+E+ell)/10=1 := by omega
    have hm : (2*W+E)%10=2*W+E-10 := by omega
    omega

private theorem late_correlations
    (v f V J B l W E : Nat)
    (hf : f≤1) (hJ : J≤1) (hl : l≤1)
    (hV : V=(v+f)%10+(v+1)%10)
    (hB : B=3+(V+J)/10+V%10)
    (hW : W=2*(B-10)+l)
    (hcut : ((W=0 ∨ W=1 ∨ W=2) ∧ E=1) ∨
      ((W=5 ∨ W=6 ∨ W=7) ∧ E=0))
    (hf9 : v=9 → f=0) :
    (v=8 → l=f ∧ E+f=1) ∧
    (v=9 → f=0 ∧ E=0 ∧ (J=0 → l=1)) := by
  constructor
  · intro hv
    rcases bit_cases f hf with hf0 | hf1 <;> omega
  · intro hv
    have hf0 := hf9 hv
    omega

private theorem low_eight_projection
    (y g h U J X theta : Nat)
    (hg : g≤1) (hh : h≤1) (htheta : theta≤1)
    (hcut : (y+g)/10=0)
    (hU : U=(y+g)%10+y%10)
    (hJ : J=(U+h)/10)
    (hX : X=(17+J)%10+(U+1)%10)
    (hl : (X+theta)/10=0) :
    y=0 ∨ y=4 ∨ y=5 := by
  have hy : y≤9 := by omega
  have hu : U=2*y+g := by omega
  have hUb : U≤18 := by omega
  have hJb : J≤1 := by omega
  have hXb : X≤9 := by omega
  have hUc : U=0 ∨ U=1 ∨ U=9 ∨ U=10 := by omega
  omega

private theorem eight_y_cover
    (y g h f U V J X theta l : Nat)
    (hy : y≤12) (hg : g≤1) (hh : h≤1)
    (hf : f≤1) (htheta : theta≤1)
    (hcut : f=(y+g)/10)
    (hU : U=(y+g)%10+y%10)
    (hV : V=(8+f)%10+9)
    (hJ : J=(U+h)/10)
    (hX : X=(V+J)%10+(U+V/10)%10)
    (hl : l=(X+theta)/10) (hequal : l=f) :
    y=0 ∨ y=4 ∨ y=5 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12 := by
  rcases bit_cases f hf with hf0 | hf1
  · have hV17 : V=17 := by omega
    have hu : (y+g)/10=0 := by omega
    have hx : X=(17+J)%10+(U+1)%10 := by simpa only [hV17] using hX
    have hc : (X+theta)/10=0 := by omega
    have result := low_eight_projection y g h U J X theta
      hg hh htheta hu hU hJ hx hc
    omega
  · omega

private theorem nine_not_eight
    (y g h U J X theta l U12 r W C s E : Nat)
    (hg : g≤1) (hh : h≤1) (htheta : theta≤1)
    (hr : r≤1) (hs : s≤1)
    (hU : U=(y+g)%10+(y+1)%10)
    (hJ : J=(U+h)/10)
    (hX : X=(9+J)%10+U%10)
    (hl : l=(X+theta)/10)
    (hU12 : U12=(X+theta)%10+(X+1)%10)
    (hW : W=2*((3+(9+J)/10+9)-10)+l)
    (hC : C=W+(U12+r)/10+U12%10)
    (hE : E=(C+s)/10) (hE0 : E=0) :
    y≠8 := by
  intro hy8
  have hu : 17≤U ∧ U≤18 := by omega
  have hj : J=1 := by omega
  have hx : 7≤X ∧ X≤8 := by omega
  have hll : l=0 := by omega
  have hw : W=6 := by omega
  have hu12 : 15≤U12 ∧ U12≤18 := by omega
  have hcarry : (U12+r)/10=1 := by omega
  have hc : 12≤C ∧ C≤15 := by omega
  omega

private theorem q_cover_eight
    (z q delta d y : Nat) (hq : q≤18) (hdelta : delta≤1)
    (hd : d=(q+delta)/10)
    (hy : y=(z+d)%10+(q+z/10)%10)
    (hz : z=2 ∨ z=11)
    (hys : y=0 ∨ y=4 ∨ y=5 ∨ y=9 ∨ y=10 ∨ y=11 ∨ y=12) :
    GeneralizedSixthCover z q := by
  rcases hz with hz | hz
  · have hc : q=2 ∨ q=3 ∨ q=7 ∨ q=8 ∨ q=9 ∨
        q=11 ∨ q=12 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hz,hc⟩))
  · have hc : q=2 ∨ q=3 ∨ q=7 ∨ q=8 ∨
        q=11 ∨ q=12 ∨ q=16 ∨ q=17 ∨ q=18 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hc⟩)))

private theorem q_cover_nine
    (z q delta d y : Nat) (hq : q≤18) (hdelta : delta≤1)
    (hd : d=(q+delta)/10)
    (hy : y=(z+d)%10+(q+z/10)%10)
    (hz : z=3 ∨ z=12) (hy9 : y≤9) (hy8 : y≠8) :
    GeneralizedSixthCover z q := by
  rcases hz with hz | hz
  · have hc : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨
        q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=15 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,hc⟩))))
  · have hc : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=6 ∨ q=9 ∨
        q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=15 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,hc⟩))))

private theorem starting_tail_bounds
    (z v f V J B : Nat) (hs : StartingClass z v f)
    (hf : f≤1) (hJ : J≤1)
    (hV : V=(v+f)%10+(v+1)%10)
    (hB : B=3+(V+J)/10+V%10) :
    10≤B ∧ B≤13 := by
  unfold StartingClass at hs
  rcases hs with ⟨hz,hv,hf1⟩ | ⟨hz,hv⟩ | ⟨hz,hv,hf0⟩
  · omega
  · rcases bit_cases f hf with hf0 | hf1 <;> omega
  · omega

private theorem two_y_bound
    (z d y q : Nat) (hd : d≤1) (hz : z=2 ∨ z=11)
    (hy : y=(z+d)%10+(q+z/10)%10) : y≤12 := by
  rcases hz with hz | hz <;> omega

private theorem zero_carry_bound (y g : Nat)
    (hcut : (y+g)/10=0) : y≤9 := by omega

private theorem starting_class_nine (z v f : Nat)
    (hs : StartingClass z v f) (hv : v=9) : f=0 := by
  unfold StartingClass at hs
  omega

private theorem reference_q_cover
    (z q delta d y g X theta : Nat) (hz : z=1 ∨ z=10)
    (hp : ExceptionalReferenceFifthProfile z q delta d y g X theta) :
    GeneralizedSixthCover z q := by
  unfold ExceptionalReferenceFifthProfile at hp
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega⟩
  · exact Or.inr (Or.inl ⟨hz,by omega⟩)

private theorem starting_class_two (z v f : Nat)
    (hs : StartingClass z v f) (hz : z=2 ∨ z=11) : v=8 := by
  unfold StartingClass at hs
  omega

private theorem starting_class_three (z v f : Nat)
    (hs : StartingClass z v f) (hz : z=3 ∨ z=12) : v=9 := by
  unfold StartingClass at hs
  omega

/-- Actual Phase11 tail [X,B,4,5], with 10<=B<=13.
The independent Phase14 incoming carry is retained explicitly. -/
private theorem generalized_late_rows
    (A L H : Nat → Nat → Nat)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (h11 : H 11 5=0) (h12 : H 12 5=1)
    (h13 : H 13 5=0) (h14 : H 14 5=0)
    (hodd : ∀ u, u=11 ∨ u=13 → ∀ i, i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 → ∀ i, 1≤i → i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (hB : 10≤A 11 2 ∧ A 11 2≤13)
    (hp : A 11 3=4) (hd : A 11 4=5)
    (hT : A 15 4=2 ∨ A 15 4=4 ∨ A 15 4=6) :
    L 11 2=(A 11 1+L 11 1)/10 ∧
    A 12 1=(A 11 1+L 11 1)%10+(A 11 1+1)%10 ∧
    A 12 2=2*(A 11 2-10)+L 11 2 ∧
    A 13 2=A 12 2+(A 12 1+L 12 1)/10+A 12 1%10 ∧
    L 13 3=(A 13 2+L 13 2)/10 ∧
    (((A 12 2=0 ∨ A 12 2=1 ∨ A 12 2=2) ∧ L 13 3=1) ∨
      ((A 12 2=5 ∨ A 12 2=6 ∨ A 12 2=7) ∧ L 13 3=0)) := by
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(A 11 2+L 11 2)/10 := by
    exact hlow 11 2 (by omega)
  have l113 : L 11 3=1 := by have hb:=hL 11 2; omega
  have lo113 : L 11 4=(4+1)/10 := by
    simpa only [hp,l113] using hlow 11 3 (by omega)
  have l114 : L 11 4=0 := lo113
  have hi114 : H 11 4=(5+0)/10 := by
    simpa only [hd,h11] using hhigh 11 4 (by omega)
  have high114 : H 11 4=0 := hi114
  have hi113 : H 11 3=(4+0)/10 := by
    simpa only [hp,high114] using hhigh 11 3 (by omega)
  have high113 : H 11 3=0 := hi113
  have hi112 : H 11 2=(A 11 2+0)/10 := by
    simpa only [high113] using hhigh 11 2 (by omega)
  have high112 : H 11 2=1 := by omega
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+1)%10 := by
    simpa only [high112] using hodd 11 (Or.inl rfl) 1 (by omega)
  have od112 : A 12 2=(A 11 2+L 11 2)%10+A 11 2%10 := by
    simpa only [high113,Nat.add_zero] using hodd 11 (Or.inl rfl) 2 (by omega)
  have a122 : A 12 2=2*(A 11 2-10)+L 11 2 := by
    have hb:=hL 11 2
    omega
  have wbound : A 12 2≤7 := by have hb:=hL 11 2; omega
  have od113 : A 12 3=(4+1)%10+(4+0)%10 := by
    simpa only [hp,l113,high114] using hodd 11 (Or.inl rfl) 3 (by omega)
  have a123 : A 12 3=9 := od113
  have od114 : A 12 4=(5+0)%10+(5+0)%10 := by
    simpa only [hd,l114,h11] using hodd 11 (Or.inl rfl) 4 (by omega)
  have a124 : A 12 4=10 := od114
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by omega)
  have l123 : L 12 3=0 := by have hb:=hL 12 2; omega
  have lo123 : L 12 4=(9+0)/10 := by
    simpa only [a123,l123] using hlow 12 3 (by omega)
  have l124 : L 12 4=0 := lo123
  have hi124 : H 12 4=(10+1)/10 := by
    simpa only [a124,h12] using hhigh 12 4 (by omega)
  have high124 : H 12 4=1 := hi124
  have hi123 : H 12 3=(9+1)/10 := by
    simpa only [a123,high124] using hhigh 12 3 (by omega)
  have high123 : H 12 3=1 := hi123
  have hi122 : H 12 2=(A 12 2+1)/10 := by
    simpa only [high123] using hhigh 12 2 (by omega)
  have high122 : H 12 2=0 := by omega
  have ev122 : A 13 2=(A 12 2+L 12 2)%10+A 12 1%10 := by
    simpa only [high122,Nat.add_zero] using heven 12 (Or.inl rfl) 2 (by omega) (by omega)
  have c13 : A 13 2=A 12 2+(A 12 1+L 12 1)/10+A 12 1%10 := by
    have hb:=hL 12 2
    have hm : (A 12 2+L 12 2)%10=A 12 2+L 12 2 := by omega
    simpa only [hm,lo121] using ev122
  have ev123 : A 13 3=(9+0)%10+(A 12 2+1)%10 := by
    simpa only [a123,l123,high123] using heven 12 (Or.inl rfl) 3 (by omega) (by omega)
  have a133 : A 13 3=10+A 12 2 := by omega
  have ev124 : A 13 4=(10+0)%10+(9+1)%10 := by
    simpa only [a124,l124,a123,high124] using heven 12 (Or.inl rfl) 4 (by omega) (by omega)
  have a134 : A 13 4=0 := ev124
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have lo133 : L 13 4=(10+A 12 2+L 13 3)/10 := by
    simpa only [a133] using hlow 13 3 (by omega)
  have l134 : L 13 4=1 := by have hb:=hL 13 3; omega
  have hi134 : H 13 4=(0+0)/10 := by
    simpa only [a134,h13] using hhigh 13 4 (by omega)
  have high134 : H 13 4=0 := hi134
  have od133 : A 14 3=(10+A 12 2+L 13 3)%10+(10+A 12 2)%10 := by
    simpa only [a133,high134,Nat.add_zero] using hodd 13 (Or.inr rfl) 3 (by omega)
  have a143 : A 14 3=2*A 12 2+L 13 3 := by have hb:=hL 13 3; omega
  have od134 : A 14 4=(0+1)%10+(0+0)%10 := by
    simpa only [a134,l134,h13] using hodd 13 (Or.inr rfl) 4 (by omega)
  have a144 : A 14 4=1 := od134
  have lo143 : L 14 4=(2*A 12 2+L 13 3+L 14 3)/10 := by
    simpa only [a143] using hlow 14 3 (by omega)
  have hi144 : H 14 4=(1+0)/10 := by
    simpa only [a144,h14] using hhigh 14 4 (by omega)
  have high144 : H 14 4=0 := hi144
  have ev144 : A 15 4=(1+L 14 4)%10+(2*A 12 2+L 13 3)%10 := by
    simpa only [a144,a143,high144,Nat.add_zero] using heven 14 (Or.inr rfl) 4 (by omega) (by omega)
  have t15 : A 15 4=1+(2*A 12 2+L 13 3+L 14 3)/10+
      (2*A 12 2+L 13 3)%10 := by
    have hb:=hL 14 4
    have hm : (1+L 14 4)%10=1+L 14 4 := by omega
    simpa only [hm,lo143] using ev144
  have cut := late_cut_projection (A 12 2) (L 13 3) (L 14 3) (A 15 4)
    wbound (hL 13 3) (hL 14 3) t15 hT
  exact ⟨lo111,od111,a122,c13,lo132,cut⟩

/-- Every symbol below remains a selected cell or carry of one history. -/
private theorem generalized_scalar
    (A L H : Nat → Nat → Nat) (q delta : Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (h8 : H 8 5=0) (h9 : H 9 5=0) (h10 : H 10 5=1)
    (h11 : H 11 5=0) (h12 : H 12 5=1) (h13 : H 13 5=0)
    (h14 : H 14 5=0) (h16 : H 16 5=1) (h17 : H 17 5=0)
    (hodd : ∀ u, u=9 ∨ u=11 ∨ u=13 ∨ u=17 → ∀ i, i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16 →
      ∀ i, 1≤i → i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (ha : A 8 1=6 ∨ A 8 1=15)
    (hb : A 8 2=5 ∨ A 8 2=14)
    (hc : A 8 3=5 ∨ A 8 3=14)
    (hd8 : A 8 4=10)
    (hprofile : FifthProfile (A 8 1) (A 8 2) (A 8 0)
      (L 8 0) (L 8 1) (A 9 1) (L 9 1) (A 9 2) (L 9 2))
    (hq : q≤18) (hdelta : delta≤1)
    (inlet8 : L 8 0=(q+delta)/10)
    (edge80 : A 9 0=(A 8 0+L 8 0)%10+(q+H 8 0)%10)
    (raw16 : A 16 4=10+L 15 5)
    (crop15 : A 16 3=(A 15 4+L 15 4)%10+A 15 4%10)
    (term16 : 2=L 16 5+(A 16 4+1)%10)
    (term18 : 1=L 18 5+A 18 4%10)
    (exit17 : L 17 5=0) :
    GeneralizedSixthProfile (A 8 0) q delta (L 8 0)
      (A 9 0) (L 9 0) (L 9 1) (L 10 1) (L 11 2) (L 13 3) := by
  have start := starting_class (A 8 1) (A 8 2) (A 8 0)
    (L 8 0) (L 8 1) (A 9 1) (L 9 1) (A 9 2) (L 9 2)
    (hL 8 0) ha hb hprofile
  have classes := start.1
  have a92 : A 9 2=11 := start.2.1
  have l92 : L 9 2=0 := start.2.2
  have hzall : A 8 0=1 ∨ A 8 0=10 ∨ A 8 0=2 ∨
      A 8 0=11 ∨ A 8 0=3 ∨ A 8 0=12 := by
    have hh := classes
    unfold StartingClass at hh
    omega
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have lo82 : L 8 3=(A 8 2+L 8 2)/10 := hlow 8 2 (by omega)
  have lo83 : L 8 4=(A 8 3+L 8 3)/10 := hlow 8 3 (by omega)
  have hi84 : H 8 4=(10+0)/10 := by
    simpa only [hd8,h8] using hhigh 8 4 (by omega)
  have high84 : H 8 4=1 := hi84
  have hi83 : H 8 3=(A 8 3+1)/10 := by
    simpa only [high84] using hhigh 8 3 (by omega)
  have hi82 : H 8 2=(A 8 2+H 8 3)/10 := hhigh 8 2 (by omega)
  have hi81 : H 8 1=(A 8 1+H 8 2)/10 := hhigh 8 1 (by omega)
  have hi80 : H 8 0=(A 8 0+H 8 1)/10 := hhigh 8 0 (by omega)
  have high83bound : H 8 3≤1 := by rcases hc with hc | hc <;> omega
  have high82bound : H 8 2≤1 := by rcases hb with hb | hb <;> omega
  have high81bound : H 8 1≤1 := by rcases ha with ha | ha <;> omega
  have high80 : H 8 0=A 8 0/10 := by
    rcases hzall with hz | hz | hz | hz | hz | hz <;> omega
  have ev83 : A 9 3=(A 8 3+L 8 3)%10+(A 8 2+H 8 3)%10 :=
    heven 8 (Or.inl rfl) 3 (by omega) (by omega)
  have ev84 : A 9 4=(10+L 8 4)%10+(A 8 3+1)%10 := by
    simpa only [hd8,high84] using heven 8 (Or.inl rfl) 4 (by omega) (by omega)
  obtain ⟨a93,a94⟩ := existingFifthReferencePair (A 8 2) (A 8 3)
    (L 8 2) (L 8 3) (L 8 4) (H 8 3) (A 9 3) (A 9 4)
    hb hc (hL 8 2) lo82 lo83 hi83 ev83 ev84
  have lo92 : L 9 3=(11+0)/10 := by
    simpa only [a92,l92] using hlow 9 2 (by omega)
  have l93 : L 9 3=1 := lo92
  have lo93 : L 9 4=(10+1)/10 := by
    simpa only [a93,l93] using hlow 9 3 (by omega)
  have l94 : L 9 4=1 := lo93
  have hi94 : H 9 4=(6+0)/10 := by
    simpa only [a94,h9] using hhigh 9 4 (by omega)
  have high94 : H 9 4=0 := hi94
  have hi93 : H 9 3=(10+0)/10 := by
    simpa only [a93,high94] using hhigh 9 3 (by omega)
  have high93 : H 9 3=1 := hi93
  have hi92 : H 9 2=(11+1)/10 := by
    simpa only [a92,high93] using hhigh 9 2 (by omega)
  have high92 : H 9 2=1 := hi92
  have hi91 : H 9 1=(A 9 1+1)/10 := by
    simpa only [high92] using hhigh 9 1 (by omega)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+(A 9 1+1)/10)%10 := by
    simpa only [hi91] using hodd 9 (Or.inl rfl) 0 (by omega)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+1)%10 := by
    simpa only [high92] using hodd 9 (Or.inl rfl) 1 (by omega)
  have od92 : A 10 2=(11+0)%10+(11+1)%10 := by
    simpa only [a92,l92,high93] using hodd 9 (Or.inl rfl) 2 (by omega)
  have a102 : A 10 2=3 := od92
  have od93 : A 10 3=(10+1)%10+(10+0)%10 := by
    simpa only [a93,l93,high94] using hodd 9 (Or.inl rfl) 3 (by omega)
  have a103 : A 10 3=1 := od93
  have od94 : A 10 4=(6+1)%10+(6+0)%10 := by
    simpa only [a94,l94,h9] using hodd 9 (Or.inl rfl) 4 (by omega)
  have a104 : A 10 4=13 := od94
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by omega)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by omega)
  have lo102 : L 10 3=(3+L 10 2)/10 := by
    simpa only [a102] using hlow 10 2 (by omega)
  have l103 : L 10 3=0 := by have hb:=hL 10 2; omega
  have lo103 : L 10 4=(1+0)/10 := by
    simpa only [a103,l103] using hlow 10 3 (by omega)
  have l104 : L 10 4=0 := lo103
  have hi104 : H 10 4=(13+1)/10 := by
    simpa only [a104,h10] using hhigh 10 4 (by omega)
  have high104 : H 10 4=1 := hi104
  have hi103 : H 10 3=(1+1)/10 := by
    simpa only [a103,high104] using hhigh 10 3 (by omega)
  have high103 : H 10 3=0 := hi103
  have hi102 : H 10 2=(3+0)/10 := by
    simpa only [a102,high103] using hhigh 10 2 (by omega)
  have high102 : H 10 2=0 := hi102
  have hi101 : H 10 1=A 10 1/10 := by
    simpa only [high102,Nat.add_zero] using hhigh 10 1 (by omega)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+A 10 1/10)%10 := by
    simpa only [hi101] using heven 10 (Or.inr (Or.inl rfl)) 1 (by omega) (by omega)
  have ev102 : A 11 2=(3+L 10 2)%10+A 10 1%10 := by
    simpa only [a102,high102,Nat.add_zero] using heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have b11 : A 11 2=3+(A 10 1+L 10 1)/10+A 10 1%10 := by
    have hb:=hL 10 2
    have hm : (3+L 10 2)%10=3+L 10 2 := by omega
    simpa only [hm,lo101] using ev102
  have ev103 : A 11 3=(1+0)%10+(3+0)%10 := by
    simpa only [a103,l103,a102,high103] using heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have a113 : A 11 3=4 := ev103
  have ev104 : A 11 4=(13+0)%10+(1+1)%10 := by
    simpa only [a104,l104,a103,high104] using heven 10 (Or.inr (Or.inl rfl)) 4 (by omega) (by omega)
  have a114 : A 11 4=5 := ev104
  have bbound := starting_tail_bounds (A 8 0) (A 9 1) (L 9 1)
    (A 10 1) (L 10 1) (A 11 2) classes (hL 9 1) (hL 10 1) od91 b11
  have t15 := existingGeneralizedLast15 A L H hA hL hlow hhigh h16 h17
    raw16 crop15 term16 term18 exit17
    (heven 16 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 4 (by omega) (by omega))
    (hodd 17 (Or.inr (Or.inr (Or.inr rfl))) 4 (by omega))
  obtain ⟨lEq,uEq,wEq,cEq,eEq,cut⟩ :=
    generalized_late_rows A L H hL hlow hhigh h11 h12 h13 h14
      (by
        intro u hu i hi
        rcases hu with rfl | rfl
        · exact hodd 11 (Or.inr (Or.inl rfl)) i hi
        · exact hodd 13 (Or.inr (Or.inr (Or.inl rfl))) i hi)
      (by
        intro u hu i hi hj
        rcases hu with rfl | rfl
        · exact heven 12 (Or.inr (Or.inr (Or.inl rfl))) i hi hj
        · exact heven 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) i hi hj)
      bbound a113 a114 t15
  have corr := late_correlations (A 9 1) (L 9 1) (A 10 1)
    (L 10 1) (A 11 2) (L 11 2) (A 12 2) (L 13 3)
    (hL 9 1) (hL 10 1) (hL 11 2) od91 b11 wEq cut
    (starting_class_nine (A 8 0) (A 9 1) (L 9 1) classes)
  have yeq : A 9 0=(A 8 0+L 8 0)%10+(q+A 8 0/10)%10 := by
    simpa only [high80] using edge80
  have qcover : GeneralizedSixthCover (A 8 0) q := by
    rcases classes with ⟨hz,hv,hf⟩ | ⟨hz,hv⟩ | ⟨hz,hv,hf⟩
    · have prior := existingGeneralizedReferenceScalar A L H q delta
        hA hL hlow hhigh h8 h9 h10 h11 h12 h13 h14 h16 h17
        hodd heven hz ha hb hc hd8 hprofile hq hdelta inlet8 edge80
        raw16 crop15 term16 term18 exit17
      exact reference_q_cover (A 8 0) q delta (L 8 0) (A 9 0)
        (L 9 0) (A 11 1) (L 11 1) hz prior
    · have hybound := two_y_bound (A 8 0) (L 8 0) (A 9 0) q
        (hL 8 0) hz yeq
      have u8 : A 10 0=(A 9 0+L 9 0)%10+A 9 0%10 := by
        simpa only [hv,Nat.add_zero] using od90
      have v8 : A 10 1=(8+L 9 1)%10+9 := by
        simpa only [hv] using od91
      have ycover := eight_y_cover (A 9 0) (L 9 0) (L 10 0) (L 9 1)
        (A 10 0) (A 10 1) (L 10 1) (A 11 1) (L 11 1) (L 11 2)
        hybound (hL 9 0) (hL 10 0) (hL 9 1) (hL 11 1)
        lo90 u8 v8 lo100 ev101 lEq (corr.1 hv).1
      exact q_cover_eight (A 8 0) q delta (L 8 0) (A 9 0)
        hq hdelta inlet8 yeq hz ycover
    · have v9 : A 10 1=9 := by simpa only [hv,hf] using od91
      have u9 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
        simpa only [hv] using od90
      have x9 : A 11 1=(9+L 10 1)%10+A 10 0%10 := by
        simpa only [v9,Nat.add_zero] using ev101
      have w9 : A 12 2=2*((3+(9+L 10 1)/10+9)-10)+L 11 2 := by
        simpa only [b11,v9] using wEq
      have ybound := zero_carry_bound (A 9 0) (L 9 0) (lo90.symm.trans hf)
      have not8 := nine_not_eight (A 9 0) (L 9 0) (L 10 0)
        (A 10 0) (L 10 1) (A 11 1) (L 11 1) (L 11 2)
        (A 12 1) (L 12 1) (A 12 2) (A 13 2) (L 13 2) (L 13 3)
        (hL 9 0) (hL 10 0) (hL 11 1) (hL 12 1) (hL 13 2)
        u9 lo100 x9 lEq uEq w9 cEq eEq (corr.2 hv).2.1
      exact q_cover_nine (A 8 0) q delta (L 8 0) (A 9 0)
        hq hdelta inlet8 yeq hz ybound not8
  refine ⟨qcover,inlet8,yeq,lo90,?_,?_⟩
  · intro hz
    exact corr.1 (starting_class_two (A 8 0) (A 9 1) (L 9 1) classes hz)
  · intro hz
    exact corr.2 (starting_class_three (A 8 0) (A 9 1) (L 9 1) classes hz)

/-- Full third-family sixth-cell cover, without assuming the fifth cell
is 1 or 10. At width6 the sixth coefficient is exactly the first cap
cell. Every carry remains the actual scan of this SAME return. -/
theorem returning_phase_eight_generalized_exceptional_sixth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    GeneralizedSixthProfile (capCell k R 8 5) (capCell k R 8 6)
      (capLow k R 8 6) (capLow k R 8 5)
      (capCell k R 9 5) (capLow k R 9 5)
      (capLow k R 9 4) (capLow k R 10 4)
      (capLow k R 11 3) (capLow k R 13 2) := by
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let q := cell (Q 8) (j-1)
  let delta := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingFifthEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+5 := by
    have hb := (existingFifthPorts u).1
    have hr := existingFifthWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr,j] <;> omega
  have hcrop (u : Nat) (hu : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18)) :
      (rightFrameAt u).targetLeft.length=0 := by
    have hc : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨
        u=14 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hA (u i : Nat) : A u i≤18 :=
    existingFifthCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingFifthLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤4) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingFifthLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤4) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingFifthHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen]; omega)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 5=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+5)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length]
    rfl
  have hlowEnd (u : Nat) : L u 5=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+5)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 4 :=
    existingFifthReverseHead (Q u) (j+4) (by rw [hlen] <;> omega)
  have hodd (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13 ∨ u=17)
      (i : Nat) (hi : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have hb : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hp : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=8 ∨ u=10 ∨ u=12 ∨ u=14 ∨ u=16)
      (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have hb : (8≤u ∧ u≤14) ∨ (16≤u ∧ u≤18) := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hp : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    have hj : j+i-1=j+(i-1) := by omega
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hcrop u hb]; omega) (by rw [hcrop u hb,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,cell,hcrop u hb,Nat.sub_zero,hp,ite_true,hj] using hs
  have crop15 : A 16 3=(A 15 4+L 15 4)%10+A 15 4%10 := by
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hp : ¬15%2=0 := by omega
    have hj : j+4-1=j+3 := by omega
    have hh : highAt (Q 15) (rightFrameAt 15).highIn (j+5)=0 := by
      change H 15 5=0
      rw [hhighEnd] <;> rfl
    have hs := right_cap_interior_step 15 (j+4) (Q 15) (Q 16)
      (hedge 15) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; dsimp [j]; omega) (by rw [hc,hlen]; omega)
    simpa only [A,L,H,cell,hc,hj,hp,ite_false,Nat.add_assoc,hh,Nat.add_zero] using hs
  have raw16 : A 16 4=10+L 15 5 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fl0 : (rightFrameAt 15).lowHead0=[5] := rfl
    have fl1 : (rightFrameAt 15).lowHead1=[6] := rfl
    have fh0 : (rightFrameAt 15).highLeft0=[] := rfl
    have fh1 : (rightFrameAt 15).highLeft1=[] := rfl
    have fr0 : (rightFrameAt 15).highRight0=[5] := rfl
    have fr1 : (rightFrameAt 15).highRight1=[5] := rfl
    have hpad : (if exitCarry (Q 15) (rightFrameAt 15).lowIn=0
        then (rightFrameAt 15).lowHead0 else (rightFrameAt 15).lowHead1)=
        [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] := by
      have hb : exitCarry (Q 15) (rightFrameAt 15).lowIn=0 ∨
          exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := by omega
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hhi : (rightFrameAt 15).highIn=0 := rfl
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,ite_self,hhi]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingFifthOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      omega
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+4)=(Q 15).length := by
      rw [hc,hlen]
      omega
    have hm := existingFifthMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+4) (by rw [hlen]; omega)
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 4 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term16 : 2=L 16 5+(A 16 4+1)%10 := by
    have ht := even_edge_last_output 16 (periodicRow (304*k) R 16) (Q 17)
      (by rw [existingFifthWidth k R hk h 16]; omega) (hedge 16)
      (by rfl) (by rfl) (by change (Q 16).length=(Q 17).length; rw [hlen,hlen])
    change 2=0+exitCarry (Q 16) (rightFrameAt 16).lowIn+
      ((Q 16).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 16,hlast 16] using ht
  have term18 : 1=L 18 5+A 18 4%10 := by
    have ht := even_edge_last_output 18 (periodicRow (304*k) R 18) (Q 19)
      (by rw [existingFifthWidth k R hk h 18]; omega) (hedge 18)
      (by rfl) (by rfl) (by change (Q 18).length=(Q 19).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 18) (rightFrameAt 18).lowIn+
      ((Q 18).reverse.headD 0+0)%10 at ht
    simp only [Nat.add_zero,←hlowEnd 18,hlast 18] at ht
    omega
  have exit17 : L 17 5=0 := by
    rw [hlowEnd]
    exact existingFifthOddExit (rightFrameAt 17) (Q 17) (Q 18) 2
      (low_in_le 17) (hedge 17) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hq : q≤18 := existingFifthCellBound (Q 8) (hedge 8).1 (j-1)
  have hdelta : delta≤1 :=
    existingFifthLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
      (j-1) (low_in_le 8)
  have inlet8 : L 8 0=(q+delta)/10 := by
    have hh := existingFifthLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
      (by rw [hlen]; dsimp [j]; omega)
    have hj : j-1+1=j := by dsimp [j]; omega
    simpa only [L,q,delta,hj,Nat.add_zero] using hh
  have edge80 : A 9 0=(A 8 0+L 8 0)%10+(q+H 8 0)%10 := by
    have hc : (rightFrameAt 8).targetLeft.length=0 := rfl
    have hp : 8%2=0 := by omega
    have hs := right_cap_interior_step 8 j (Q 8) (Q 9)
      (hedge 8) (by dsimp [j]; omega) (by rw [hlen]; omega)
      (by rw [hc]; omega) (by rw [hc,Nat.sub_zero,hlen]; omega)
    simpa only [A,L,H,q,cell,hc,Nat.sub_zero,Nat.add_zero,hp,ite_true] using hs
  have hcap (u i : Nat) (hi : i≤4) : A u i=capCell k R u (5-i) := by
    have hb : (word u).length=8 := (existingFifthPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(5-i)) := by
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
    rw [hj]
    exact existingFifthAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(5-i))
  have hlowcap (u i : Nat) (hi : i≤4) : L u i=capLow k R u (5-i) := by
    have hj : j+i=8+(R 0).length-(5-i) := by dsimp [j]; omega
    change lowAt (Q u) (rightFrameAt u).lowIn (j+i)=
      lowAt (Q u) (rightFrameAt u).lowIn (8+(R 0).length-(5-i))
    exact congrArg (fun n => lowAt (Q u) (rightFrameAt u).lowIn n) hj
  have hqcap : q=capCell k R 8 6 := by
    have hb : (word 8).length=8 := (existingFifthPorts 8).1
    have hj : j-1=(word 8).length+((R 0).length-6) := by dsimp [j]; omega
    change (word 8++periodicRow (304*k) R 8).getD (j-1) 0=
      (periodicRow (304*k) R 8).getD ((R 0).length-6) 0
    rw [hj]
    exact existingFifthAppendGet (word 8) (periodicRow (304*k) R 8)
      ((R 0).length-6)
  have hdeltacap : delta=capLow k R 8 6 := by
    have hj : j-1=8+(R 0).length-6 := by dsimp [j]; omega
    change lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)=
      lowAt (Q 8) (rightFrameAt 8).lowIn (8+(R 0).length-6)
    exact congrArg (fun n => lowAt (Q 8) (rightFrameAt 8).lowIn n) hj
  have hc80 : A 8 0=capCell k R 8 5 := hcap 8 0 (by omega)
  have hc81 : A 8 1=capCell k R 8 4 := hcap 8 1 (by omega)
  have hc82 : A 8 2=capCell k R 8 3 := hcap 8 2 (by omega)
  have hc83 : A 8 3=capCell k R 8 2 := hcap 8 3 (by omega)
  have hc84 : A 8 4=capCell k R 8 1 := hcap 8 4 (by omega)
  have hl80 : L 8 0=capLow k R 8 5 := hlowcap 8 0 (by omega)
  have hl81 : L 8 1=capLow k R 8 4 := hlowcap 8 1 (by omega)
  have hc90 : A 9 0=capCell k R 9 5 := hcap 9 0 (by omega)
  have hc91 : A 9 1=capCell k R 9 4 := hcap 9 1 (by omega)
  have hc92 : A 9 2=capCell k R 9 3 := hcap 9 2 (by omega)
  have hl90 : L 9 0=capLow k R 9 5 := hlowcap 9 0 (by omega)
  have hl91 : L 9 1=capLow k R 9 4 := hlowcap 9 1 (by omega)
  have hl92 : L 9 2=capLow k R 9 3 := hlowcap 9 2 (by omega)
  have hc111 : A 11 1=capCell k R 11 4 := hcap 11 1 (by omega)
  have hl111 : L 11 1=capLow k R 11 4 := hlowcap 11 1 (by omega)
  have ha8 : A 8 1=6 ∨ A 8 1=15 := by simpa only [hc81] using ha
  have hb8 : A 8 2=5 ∨ A 8 2=14 := by simpa only [hc82] using hb
  have hc8 : A 8 3=5 ∨ A 8 3=14 := by simpa only [hc83] using hc
  have hd8 : A 8 4=10 :=
    hc84.trans (returning_phase_eight_suffix_alternatives k R hk h (by omega)).1
  have prior : FifthProfile (A 8 1) (A 8 2) (A 8 0)
      (L 8 0) (L 8 1) (A 9 1) (L 9 1) (A 9 2) (L 9 2) := by
    simpa only [hc80,hc81,hc82,hl80,hl81,hc91,hl91,hc92,hl92] using
      returning_phase_eight_third_family_fifth_profile k R hk h (by omega) hb hc
  have result := generalized_scalar A L H q delta hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl)
    hodd heven ha8 hb8 hc8 hd8 prior hq hdelta inlet8 edge80
    raw16 crop15 term16 term18 exit17
  have hl101 : L 10 1=capLow k R 10 4 := hlowcap 10 1 (by omega)
  have hl112 : L 11 2=capLow k R 11 3 := hlowcap 11 2 (by omega)
  have hl133 : L 13 3=capLow k R 13 2 := hlowcap 13 3 (by omega)
  simpa only [hc80,hqcap,hdeltacap,hl80,hc90,hl90,hl91,hl101,hl112,hl133] using result

#print axioms returning_phase_eight_generalized_exceptional_sixth_profile

end NeutralNineCap.EightBulkPhaseEightGeneralizedSixthRestriction
