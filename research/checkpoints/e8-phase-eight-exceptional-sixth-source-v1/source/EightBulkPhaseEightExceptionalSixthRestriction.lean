import P196.NeutralNineCap.EightBulkPhaseEightFifthCellRestriction

/-!
A conditional actual-sixth-cell restriction inside the two exceptional
Phase8 fourth-last cases6 and15. The actual fifth-last coefficient is
explicitly1 or10. One SAME positive304*k return supplies every cell,
forward carry, reverse carry, and crop15 terminal used below.

The imported FifthCell source is pending. Its ThirdFamily and SuffixBridge
providers remain pending, while the original Phase8 object is separately
accepted. No executable merged input, unconditional occurrence, or return
realization is asserted. This source has not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkPhaseEightSuffixRestriction
open NeutralNineCap.EightBulkPhaseEightThirdFamilyRestriction
open NeutralNineCap.EightBulkPhaseEightFifthCellRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingExceptionalCroppedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseEightFifthCellRestriction
    `NeutralNineCap.EightBulkPhaseEightFifthCellRestriction.cropped_last_profile))

/-- The two actual predecessor alternatives retain their actual Phase9
inlet and the corresponding Phase11 fourth-last entering carry. -/
def ExceptionalReferenceFifthProfile (z q delta d y g X theta : Nat) : Prop :=
  (q=18 ∧ d=1 ∧ y=10 ∧ g=1 ∧ X=8 ∧ theta=1) ∨
  (z=1 ∧ q=9 ∧
    ((delta=0 ∧ d=0 ∧ y=10 ∧ g=1 ∧ X=8 ∧ theta=1) ∨
     (delta=1 ∧ d=1 ∧ y=11 ∧ g=0 ∧ X=9 ∧ theta=0)))

private theorem bit_cases (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by omega

/-- A small exact scalar consequence of the actual Phase11--15 trace.
The actual crop15/terminal16--18 supplier has already restricted T. -/
private theorem four_head_small_projection
    (X theta l U r C s E T : Nat)
    (hX : X=6 ∨ X=7 ∨ X=8 ∨ X=9 ∨ X=10)
    (htheta : theta≤1) (hr : r≤1) (hs : s≤1) (hE : E≤1)
    (hl : l=(X+theta)/10)
    (hU : U=(X+theta)%10+(X+1)%10)
    (hC : C=l+(U+r)/10+U%10)
    (hcut : E=(C+s)/10)
    (hT : T=1+2*l+E)
    (hterminal : T=2 ∨ T=4 ∨ T=6) :
    (X=8 ∧ theta=1) ∨ (X=9 ∧ theta=0) := by
  rcases hX with hX | hX | hX | hX | hX <;>
    rcases bit_cases theta htheta with ht | ht <;> omega

private theorem starting_small_shape
    (y g h U J X : Nat)
    (hy : y≤11) (hg : g≤1) (hh : h≤1)
    (hcut : (y+g)/10=1)
    (hU : U=(y+g)%10+y%10)
    (hJ : J=(U+h)/10)
    (hX : X=(16+J)%10+(U+1)%10) :
    X=6 ∨ X=7 ∨ X=8 ∨ X=9 ∨ X=10 := by
  have yc : (y=9 ∧ g=1) ∨ y=10 ∨ y=11 := by omega
  rcases yc with yc | yc | yc <;>
    rcases bit_cases g hg with hg | hg <;>
    rcases bit_cases h hh with hh | hh <;> omega

private theorem starting_seven_projection
    (y g h U J X theta : Nat)
    (hy : y≤11) (hg : g≤1) (hh : h≤1)
    (hcut : (y+g)/10=1)
    (hU : U=(y+g)%10+y%10)
    (hJ : J=(U+h)/10)
    (hX : X=(16+J)%10+(U+1)%10)
    (hmid : (X=8 ∧ theta=1) ∨ (X=9 ∧ theta=0)) :
    (y=10 ∧ g=1 ∧ X=8 ∧ theta=1) ∨
    (y=11 ∧ g=0 ∧ X=9 ∧ theta=0) := by
  have yc : (y=9 ∧ g=1) ∨ y=10 ∨ y=11 := by omega
  rcases yc with yc | yc | yc <;>
    rcases bit_cases g hg with hg | hg <;>
    rcases bit_cases h hh with hh | hh <;> omega

private theorem phase8_predecessor_projection
    (z q delta d y g X theta : Nat)
    (hz : z=1 ∨ z=10) (hq : q≤18) (hdelta : delta≤1)
    (hd : d=(q+delta)/10)
    (hy : y=(z+d)%10+(q+z/10)%10)
    (hnext : (y=10 ∧ g=1 ∧ X=8 ∧ theta=1) ∨
      (y=11 ∧ g=0 ∧ X=9 ∧ theta=0)) :
    ExceptionalReferenceFifthProfile z q delta d y g X theta := by
  unfold ExceptionalReferenceFifthProfile
  rcases hz with hz | hz <;> rcases hnext with hn | hn <;> omega

/-- Reuse the pending FifthCell crop/terminal lemma with the actual
last two coordinates in the larger five-column window. -/
private theorem actual_last15
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (h16 : H 16 5=1) (h17 : H 17 5=0)
    (raw16 : A 16 4=10+L 15 5)
    (crop15 : A 16 3=(A 15 4+L 15 4)%10+A 15 4%10)
    (term16 : 2=L 16 5+(A 16 4+1)%10)
    (term18 : 1=L 18 5+A 18 4%10)
    (exit17 : L 17 5=0)
    (ev16 : A 17 4=(A 16 4+L 16 4)%10+(A 16 3+H 16 4)%10)
    (od17 : A 18 4=(A 17 4+L 17 4)%10+(A 17 4+H 17 5)%10) :
    A 15 4=2 ∨ A 15 4=4 ∨ A 15 4=6 := by
  have lo154 : L 15 5=(A 15 4+L 15 4)/10 := hlow 15 4 (by omega)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by omega)
  have lo164 : L 16 5=(A 16 4+L 16 4)/10 := hlow 16 4 (by omega)
  have hi164 : H 16 4=(A 16 4+1)/10 := by
    simpa only [h16] using hhigh 16 4 (by omega)
  have lo174 : L 17 5=(A 17 4+L 17 4)/10 := hlow 17 4 (by omega)
  have lo184 : L 18 5=(A 18 4+L 18 4)/10 := hlow 18 4 (by omega)
  exact existingExceptionalCroppedLast
    (A 15 4) (L 15 4) (L 15 5) (A 16 3) (L 16 3)
    (A 16 4) (L 16 4) (A 17 4) (L 17 4) (A 18 4) (L 18 4)
    (hL 15 4) (hL 15 5) (hA 16 3) (hL 16 3) (hL 16 4)
    (hL 17 4) (hA 18 4) (hL 18 4)
    lo154 crop15 raw16 lo163 (by simpa only [lo164] using term16)
    (by simpa only [hi164] using ev16) (lo174.symm.trans exit17)
    (by simpa only [h17,Nat.add_zero] using od17)
    (by simpa only [lo184] using term18)

/-- The SAME actual Phase11 tail [X,10,4,5] retains the carry entering X.
Only the five small X values produced by the earlier actual edge are used. -/
private theorem four_head_row_projection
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
    (hX : A 11 1=6 ∨ A 11 1=7 ∨ A 11 1=8 ∨ A 11 1=9 ∨ A 11 1=10)
    (hY : A 11 2=10) (hp : A 11 3=4) (hd : A 11 4=5)
    (hT : A 15 4=2 ∨ A 15 4=4 ∨ A 15 4=6) :
    (A 11 1=8 ∧ L 11 1=1) ∨ (A 11 1=9 ∧ L 11 1=0) := by
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by omega)
  have lo112 : L 11 3=(10+L 11 2)/10 := by
    simpa only [hY] using hlow 11 2 (by omega)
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
  have hi112 : H 11 2=(10+0)/10 := by
    simpa only [hY,high113] using hhigh 11 2 (by omega)
  have high112 : H 11 2=1 := hi112
  have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+1)%10 := by
    simpa only [high112] using hodd 11 (Or.inl rfl) 1 (by omega)
  have od112 : A 12 2=(10+L 11 2)%10+10%10 := by
    simpa only [hY,high113,Nat.add_zero] using hodd 11 (Or.inl rfl) 2 (by omega)
  have a122 : A 12 2=L 11 2 := by have hb:=hL 11 2; omega
  have od113 : A 12 3=(4+1)%10+(4+0)%10 := by
    simpa only [hp,l113,high114] using hodd 11 (Or.inl rfl) 3 (by omega)
  have a123 : A 12 3=9 := od113
  have od114 : A 12 4=(5+0)%10+(5+0)%10 := by
    simpa only [hd,l114,h11] using hodd 11 (Or.inl rfl) 4 (by omega)
  have a124 : A 12 4=10 := od114
  have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by omega)
  have lo122 : L 12 3=(L 11 2+L 12 2)/10 := by
    simpa only [a122] using hlow 12 2 (by omega)
  have l123 : L 12 3=0 := by have h1:=hL 11 2; have h2:=hL 12 2; omega
  have lo123 : L 12 4=(9+0)/10 := by
    simpa only [a123,l123] using hlow 12 3 (by omega)
  have l124 : L 12 4=0 := lo123
  have hi124 : H 12 4=(10+1)/10 := by
    simpa only [a124,h12] using hhigh 12 4 (by omega)
  have high124 : H 12 4=1 := hi124
  have hi123 : H 12 3=(9+1)/10 := by
    simpa only [a123,high124] using hhigh 12 3 (by omega)
  have high123 : H 12 3=1 := hi123
  have hi122 : H 12 2=(L 11 2+1)/10 := by
    simpa only [a122,high123] using hhigh 12 2 (by omega)
  have high122 : H 12 2=0 := by have hb:=hL 11 2; omega
  have ev122 : A 13 2=(L 11 2+L 12 2)%10+A 12 1%10 := by
    simpa only [a122,high122,Nat.add_zero] using heven 12 (Or.inl rfl) 2 (by omega) (by omega)
  have c13 : A 13 2=L 11 2+(A 12 1+L 12 1)/10+A 12 1%10 := by
    have h1:=hL 11 2; have h2:=hL 12 2
    have hm : (L 11 2+L 12 2)%10=L 11 2+L 12 2 := by omega
    simpa only [hm,lo121] using ev122
  have ev123 : A 13 3=(9+0)%10+(L 11 2+1)%10 := by
    simpa only [a123,l123,a122,high123] using heven 12 (Or.inl rfl) 3 (by omega) (by omega)
  have a133 : A 13 3=10+L 11 2 := by have hb:=hL 11 2; omega
  have ev124 : A 13 4=(10+0)%10+(9+1)%10 := by
    simpa only [a124,l124,a123,high124] using heven 12 (Or.inl rfl) 4 (by omega) (by omega)
  have a134 : A 13 4=0 := ev124
  have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by omega)
  have lo133 : L 13 4=(10+L 11 2+L 13 3)/10 := by
    simpa only [a133] using hlow 13 3 (by omega)
  have l134 : L 13 4=1 := by have h1:=hL 11 2; have h2:=hL 13 3; omega
  have hi134 : H 13 4=(0+0)/10 := by
    simpa only [a134,h13] using hhigh 13 4 (by omega)
  have high134 : H 13 4=0 := hi134
  have od133 : A 14 3=(10+L 11 2+L 13 3)%10+(10+L 11 2)%10 := by
    simpa only [a133,high134,Nat.add_zero] using hodd 13 (Or.inr rfl) 3 (by omega)
  have a143 : A 14 3=2*L 11 2+L 13 3 := by
    have h1:=hL 11 2; have h2:=hL 13 3; omega
  have od134 : A 14 4=(0+1)%10+(0+0)%10 := by
    simpa only [a134,l134,h13] using hodd 13 (Or.inr rfl) 4 (by omega)
  have a144 : A 14 4=1 := od134
  have lo143 : L 14 4=(2*L 11 2+L 13 3+L 14 3)/10 := by
    simpa only [a143] using hlow 14 3 (by omega)
  have l144 : L 14 4=0 := by
    have h1:=hL 11 2; have h2:=hL 13 3; have h3:=hL 14 3; omega
  have hi144 : H 14 4=(1+0)/10 := by
    simpa only [a144,h14] using hhigh 14 4 (by omega)
  have high144 : H 14 4=0 := hi144
  have ev144 : A 15 4=(1+0)%10+(2*L 11 2+L 13 3+0)%10 := by
    simpa only [a144,l144,a143,high144] using heven 14 (Or.inr rfl) 4 (by omega) (by omega)
  have t15 : A 15 4=1+2*L 11 2+L 13 3 := by
    have h1:=hL 11 2; have h2:=hL 13 3; omega
  exact four_head_small_projection (A 11 1) (L 11 1) (L 11 2)
    (A 12 1) (L 12 1) (A 13 2) (L 13 2) (L 13 3) (A 15 4)
    hX (hL 11 1) (hL 12 1) (hL 13 2) (hL 13 3)
    lo111 od111 c13 lo132 t15 hT

/-- Five actual columns plus their actual preceding sixth coefficient.
The previous FifthProfile is used as a pending theorem, not replayed. -/
private theorem exceptional_reference_scalar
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
    (hz : A 8 0=1 ∨ A 8 0=10)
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
    ExceptionalReferenceFifthProfile (A 8 0) q delta (L 8 0)
      (A 9 0) (L 9 0) (A 11 1) (L 11 1) := by
  rcases hprofile with ⟨four,inlet,image,low9,late,cover⟩
  have pair9 : A 9 2=11 ∧ L 9 2=0 := by
    unfold FourthProfile at four
    rcases ha with ha | ha <;> omega
  have a92 : A 9 2=11 := pair9.1
  have l92 : L 9 2=0 := pair9.2
  have a91 : A 9 1=7 := by
    have hbnd:=hL 8 0
    rcases ha with ha | ha <;> rcases hz with hz | hz <;>
      rcases hb with hb | hb <;> omega
  have l91 : L 9 1=1 := by
    unfold LateFiber at late
    omega
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by omega)
  have cut9 : (A 9 0+L 9 0)/10=1 := lo90.symm.trans l91
  have ybound : A 9 0≤11 := by
    have hd:=hL 8 0
    have hm := Nat.mod_lt (q+H 8 0) (by decide : 0<10)
    rcases hz with hz | hz <;> omega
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
  have high80 : H 8 0=A 8 0/10 := by
    rcases hz with hz | hz <;> rcases ha with ha | ha <;>
      rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega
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
  have hi91 : H 9 1=(7+1)/10 := by
    simpa only [a91,high92] using hhigh 9 1 (by omega)
  have high91 : H 9 1=0 := hi91
  have od90 : A 10 0=(A 9 0+L 9 0)%10+A 9 0%10 := by
    simpa only [high91,Nat.add_zero] using hodd 9 (Or.inl rfl) 0 (by omega)
  have od91 : A 10 1=(7+1)%10+(7+1)%10 := by
    simpa only [a91,l91,high92] using hodd 9 (Or.inl rfl) 1 (by omega)
  have a101 : A 10 1=16 := od91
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
  have lo101 : L 10 2=(16+L 10 1)/10 := by
    simpa only [a101] using hlow 10 1 (by omega)
  have l102 : L 10 2=1 := by have hb:=hL 10 1; omega
  have lo102 : L 10 3=(3+1)/10 := by
    simpa only [a102,l102] using hlow 10 2 (by omega)
  have l103 : L 10 3=0 := lo102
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
  have hi101 : H 10 1=(16+0)/10 := by
    simpa only [a101,high102] using hhigh 10 1 (by omega)
  have high101 : H 10 1=1 := hi101
  have ev101 : A 11 1=(16+L 10 1)%10+(A 10 0+1)%10 := by
    simpa only [a101,high101] using heven 10 (Or.inr (Or.inl rfl)) 1 (by omega) (by omega)
  have ev102 : A 11 2=(3+1)%10+(16+0)%10 := by
    simpa only [a102,l102,a101,high102] using heven 10 (Or.inr (Or.inl rfl)) 2 (by omega) (by omega)
  have a112 : A 11 2=10 := ev102
  have ev103 : A 11 3=(1+0)%10+(3+0)%10 := by
    simpa only [a103,l103,a102,high103] using heven 10 (Or.inr (Or.inl rfl)) 3 (by omega) (by omega)
  have a113 : A 11 3=4 := ev103
  have ev104 : A 11 4=(13+0)%10+(1+1)%10 := by
    simpa only [a104,l104,a103,high104] using heven 10 (Or.inr (Or.inl rfl)) 4 (by omega) (by omega)
  have a114 : A 11 4=5 := ev104
  have xsmall := starting_small_shape (A 9 0) (L 9 0) (L 10 0)
    (A 10 0) (L 10 1) (A 11 1)
    ybound (hL 9 0) (hL 10 0) cut9 od90 lo100 ev101
  have t15 := actual_last15 A L H hA hL hlow hhigh h16 h17
    raw16 crop15 term16 term18 exit17
    (heven 16 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 4 (by omega) (by omega))
    (hodd 17 (Or.inr (Or.inr (Or.inr rfl))) 4 (by omega))
  have mid := four_head_row_projection A L H hL hlow hhigh h11 h12 h13 h14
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
    xsmall a112 a113 a114 t15
  have start := starting_seven_projection (A 9 0) (L 9 0) (L 10 0)
    (A 10 0) (L 10 1) (A 11 1) (L 11 1)
    ybound (hL 9 0) (hL 10 0) cut9 od90 lo100 ev101 mid
  exact phase8_predecessor_projection (A 8 0) q delta (L 8 0)
    (A 9 0) (L 9 0) (A 11 1) (L 11 1)
    hz hq hdelta inlet8 (by simpa only [high80] using edge80) start

/-- A conditional actual-sixth profile. At width6 the sixth coefficient
is the first cap cell; every displayed index remains in the SAME cap. -/
theorem returning_phase_eight_exceptional_reference_fifth_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    ExceptionalReferenceFifthProfile (capCell k R 8 5) (capCell k R 8 6)
      (capLow k R 8 6) (capLow k R 8 5)
      (capCell k R 9 5) (capLow k R 9 5)
      (capCell k R 11 4) (capLow k R 11 4) := by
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
  have hz8 : A 8 0=1 ∨ A 8 0=10 := by simpa only [hc80] using hz
  have ha8 : A 8 1=6 ∨ A 8 1=15 := by simpa only [hc81] using ha
  have hb8 : A 8 2=5 ∨ A 8 2=14 := by simpa only [hc82] using hb
  have hc8 : A 8 3=5 ∨ A 8 3=14 := by simpa only [hc83] using hc
  have hd8 : A 8 4=10 :=
    hc84.trans (returning_phase_eight_suffix_alternatives k R hk h (by omega)).1
  have prior : FifthProfile (A 8 1) (A 8 2) (A 8 0)
      (L 8 0) (L 8 1) (A 9 1) (L 9 1) (A 9 2) (L 9 2) := by
    simpa only [hc80,hc81,hc82,hl80,hl81,hc91,hl91,hc92,hl92] using
      returning_phase_eight_third_family_fifth_profile k R hk h (by omega) hb hc
  have result := exceptional_reference_scalar A L H q delta hA hL hlow hhigh
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl) (by rw [hhighEnd] <;> rfl)
    (by rw [hhighEnd] <;> rfl)
    hodd heven hz8 ha8 hb8 hc8 hd8 prior hq hdelta inlet8 edge80
    raw16 crop15 term16 term18 exit17
  simpa only [hc80,hqcap,hdeltacap,hl80,hc90,hl90,hc111,hl111] using result

/-- Both explicit fifth-last reference values have a nonreference
actual sixth predecessor. This is not an occurrence or return exclusion. -/
theorem returning_phase_eight_exceptional_sixth_nine_or_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (hz : capCell k R 8 5=1 ∨ capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    capCell k R 8 6=9 ∨ capCell k R 8 6=18 := by
  have hp := returning_phase_eight_exceptional_reference_fifth_profile
    k R hk h hw hz ha hb hc
  unfold ExceptionalReferenceFifthProfile at hp
  omega

/-- The fifth-last value10 fixes the actual sixth predecessor and the
actual Phase9 fifth-cell coefficient and entering carry. -/
theorem returning_phase_eight_exceptional_fifth_ten_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (hz : capCell k R 8 5=10)
    (ha : capCell k R 8 4=6 ∨ capCell k R 8 4=15)
    (hb : capCell k R 8 3=5 ∨ capCell k R 8 3=14)
    (hc : capCell k R 8 2=5 ∨ capCell k R 8 2=14) :
    capCell k R 8 6=18 ∧ capCell k R 9 5=10 ∧ capLow k R 9 5=1 := by
  have hp := returning_phase_eight_exceptional_reference_fifth_profile
    k R hk h hw (Or.inr hz) ha hb hc
  unfold ExceptionalReferenceFifthProfile at hp
  omega

#print axioms returning_phase_eight_exceptional_reference_fifth_profile
#print axioms returning_phase_eight_exceptional_sixth_nine_or_eighteen
#print axioms returning_phase_eight_exceptional_fifth_ten_predecessor
end NeutralNineCap.EightBulkPhaseEightExceptionalSixthRestriction
