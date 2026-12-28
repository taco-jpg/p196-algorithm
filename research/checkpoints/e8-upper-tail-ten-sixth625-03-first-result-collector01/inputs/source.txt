import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! Width-independent tail obstruction for one SAME positive 304*k return.
The new source excludes the phase-eleven suffix [10,6,6,2,5] and sharpens
the accepted Sixth alternatives when the phase-nine fifth-last value is ten.
All ports are actual scans. The original crop at phase fifteen is retained.
SOURCE ONLY, UNCOMPILED. No history, suffix occurrence, or runtime union is asserted. -/
namespace NeutralNineCap.EightBulkUpperTailTenRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingUpperTailSeventeenFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.phase_seventeen_penult_twenty_fiber))

macro "existingUpperTailThirteenCarry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.sixth03_thirteen_carry))

private theorem phase_sixteen_tail_scalar
    (x b e f g q h2 h3 h4 y2 y3 y4 : Nat)
    (he : e≤1) (hfbit : f≤1)
    (hf : f=(x+e)/10) (hg : g=(b+f)/10) (hq : q=(13+g)/10)
    (hh4 : h4=(10+1)/10) (hh3 : h3=(13+h4)/10)
    (hh2 : h2=(b+h3)/10)
    (hy2 : y2=(b+f)%10+(x+h2)%10)
    (hy3 : y3=(13+g)%10+(b+h3)%10)
    (hy4 : y4=(10+q)%10+(13+h4)%10)
    (branch : (b=0 ∧ 9≤x ∧ x≤16) ∨ (b=1 ∧ (x=7 ∨ x=8))) :
    y4=5 ∧
      ((y3=4 ∧ (y2=1 ∨ y2=2 ∨ y2=3 ∨ y2=4 ∨ y2=5 ∨
        y2=6 ∨ y2=7 ∨ y2=9 ∨ y2=10)) ∨
       (y3=5 ∧ (y2=8 ∨ y2=9))) := by
  have hb : b≤1 := by rcases branch with r0 | r1 <;> omega
  have h41 : h4=1 := hh4
  have h31 : h3=1 := by simpa only [h41] using hh3
  have h20 : h2=0 := by
    rw [hh2,h31]
    exact Nat.div_eq_of_lt (by omega)
  have g0 : g=0 := by
    rw [hg]
    exact Nat.div_eq_of_lt (by omega)
  have q1 : q=1 := by simpa only [g0,Nat.add_zero] using hq
  have bmod : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  have y3eq : y3=4+b := by
    rw [hy3,g0,h31,Nat.add_zero,bmod]
    omega
  have y2eq : y2=b+f+x%10 := by
    rw [hy2,h20,Nat.add_zero,Nat.mod_eq_of_lt (by omega : b+f<10)]
  have y4five : y4=5 := by simpa only [q1,h41] using hy4
  rcases branch with ⟨hb0,hlo,hhi⟩ | ⟨hb1,hx⟩
  · have y3four : y3=4 := by omega
    by_cases small : x<10
    · have x9 : x=9 := by omega
      have cases2 : y2=9 ∨ y2=10 := by omega
      exact ⟨y4five,Or.inl ⟨y3four,by omega⟩⟩
    · have f1 : f=1 := by omega
      have bounds2 : 1≤y2 ∧ y2≤7 := by omega
      exact ⟨y4five,Or.inl ⟨y3four,by omega⟩⟩
  · have f0 : f=0 := by
      rw [hf]
      exact Nat.div_eq_of_lt (by rcases hx with h7 | h8 <;> omega)
    have y3five : y3=5 := by omega
    have cases2 : y2=8 ∨ y2=9 := by rcases hx with h7 | h8 <;> omega
    exact ⟨y4five,Or.inr ⟨y3five,cases2⟩⟩

private theorem row_seventeen_profile
    (A L H : Nat → Nat → Nat)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (hend : ∀ u, H u 5=(rightFrameAt u).highIn)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 →
      ∀ i, 1≤i → i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (crop15 : ∀ i, i≤3 →
      A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
        (A 15 (i+1)+H 15 (i+2))%10)
    (raw16 : A 16 4=10+L 15 5)
    (start : A 11 0=10 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5) :
    A 17 4=5 ∧
      ((A 17 3=4 ∧ (A 17 2=1 ∨ A 17 2=2 ∨ A 17 2=3 ∨ A 17 2=4 ∨
        A 17 2=5 ∨ A 17 2=6 ∨ A 17 2=7 ∨ A 17 2=9 ∨ A 17 2=10)) ∨
       (A 17 3=5 ∧ (A 17 2=8 ∨ A 17 2=9))) := by
  rcases start with ⟨a110,a111,a112,a113,a114⟩
  have h11 : H 11 5=0 := hend 11
  have h12 : H 12 5=1 := hend 12
  have h13 : H 13 5=0 := hend 13
  have h14 : H 14 5=0 := hend 14
  have h15 : H 15 5=0 := hend 15
  have h16 : H 16 5=1 := hend 16
  have row12 : A 12 0≤1 ∧ A 12 1=13 ∧ A 12 2=12 ∧
      A 12 3=4 ∧ A 12 4=10 := by
    have l110 := hL 11 0
    have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
    have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
    have lo112 : L 11 3=(A 11 2+L 11 2)/10 := hlow 11 2 (by decide)
    have lo113 : L 11 4=(A 11 3+L 11 3)/10 := hlow 11 3 (by decide)
    have hi111 : H 11 1=(A 11 1+H 11 2)/10 := hhigh 11 1 (by decide)
    have hi112 : H 11 2=(A 11 2+H 11 3)/10 := hhigh 11 2 (by decide)
    have hi113 : H 11 3=(A 11 3+H 11 4)/10 := hhigh 11 3 (by decide)
    have hi114 : H 11 4=(A 11 4+H 11 5)/10 := hhigh 11 4 (by decide)
    have od110 : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 :=
      hodd 11 (Or.inl rfl) 0 (by decide)
    have od111 : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 2)%10 :=
      hodd 11 (Or.inl rfl) 1 (by decide)
    have od112 : A 12 2=(A 11 2+L 11 2)%10+(A 11 2+H 11 3)%10 :=
      hodd 11 (Or.inl rfl) 2 (by decide)
    have od113 : A 12 3=(A 11 3+L 11 3)%10+(A 11 3+H 11 4)%10 :=
      hodd 11 (Or.inl rfl) 3 (by decide)
    have od114 : A 12 4=(A 11 4+L 11 4)%10+(A 11 4+H 11 5)%10 :=
      hodd 11 (Or.inl rfl) 4 (by decide)
    omega
  have row13 : (A 13 1=4 ∨ A 13 1=5) ∧ A 13 2=7 ∧ A 13 3=7 ∧ A 13 4=5 := by
    have l120 := hL 12 0
    have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
    have lo121 : L 12 2=(A 12 1+L 12 1)/10 := hlow 12 1 (by decide)
    have lo122 : L 12 3=(A 12 2+L 12 2)/10 := hlow 12 2 (by decide)
    have lo123 : L 12 4=(A 12 3+L 12 3)/10 := hlow 12 3 (by decide)
    have hi121 : H 12 1=(A 12 1+H 12 2)/10 := hhigh 12 1 (by decide)
    have hi122 : H 12 2=(A 12 2+H 12 3)/10 := hhigh 12 2 (by decide)
    have hi123 : H 12 3=(A 12 3+H 12 4)/10 := hhigh 12 3 (by decide)
    have hi124 : H 12 4=(A 12 4+H 12 5)/10 := hhigh 12 4 (by decide)
    have ev121 : A 13 1=(A 12 1+L 12 1)%10+(A 12 0+H 12 1)%10 :=
      heven 12 (Or.inl rfl) 1 (by decide) (by decide)
    have ev122 : A 13 2=(A 12 2+L 12 2)%10+(A 12 1+H 12 2)%10 :=
      heven 12 (Or.inl rfl) 2 (by decide) (by decide)
    have ev123 : A 13 3=(A 12 3+L 12 3)%10+(A 12 2+H 12 3)%10 :=
      heven 12 (Or.inl rfl) 3 (by decide) (by decide)
    have ev124 : A 13 4=(A 12 4+L 12 4)%10+(A 12 3+H 12 4)%10 :=
      heven 12 (Or.inl rfl) 4 (by decide) (by decide)
    omega
  have row14 : 8≤A 14 1 ∧ A 14 1≤11 ∧ A 14 2=14 ∧ A 14 3=14 ∧ A 14 4=10 := by
    have l131 := hL 13 1
    have lo131 : L 13 2=(A 13 1+L 13 1)/10 := hlow 13 1 (by decide)
    have lo132 : L 13 3=(A 13 2+L 13 2)/10 := hlow 13 2 (by decide)
    have lo133 : L 13 4=(A 13 3+L 13 3)/10 := hlow 13 3 (by decide)
    have hi132 : H 13 2=(A 13 2+H 13 3)/10 := hhigh 13 2 (by decide)
    have hi133 : H 13 3=(A 13 3+H 13 4)/10 := hhigh 13 3 (by decide)
    have hi134 : H 13 4=(A 13 4+H 13 5)/10 := hhigh 13 4 (by decide)
    have od131 : A 14 1=(A 13 1+L 13 1)%10+(A 13 1+H 13 2)%10 :=
      hodd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
    have od132 : A 14 2=(A 13 2+L 13 2)%10+(A 13 2+H 13 3)%10 :=
      hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
    have od133 : A 14 3=(A 13 3+L 13 3)%10+(A 13 3+H 13 4)%10 :=
      hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
    have od134 : A 14 4=(A 13 4+L 13 4)%10+(A 13 4+H 13 5)%10 :=
      hodd 13 (Or.inr (Or.inl rfl)) 4 (by decide)
    rcases row13.1 with r4 | r5 <;> omega
  have row15 : (A 15 2=4 ∨ A 15 2=5 ∨ A 15 2=6 ∨ A 15 2=7 ∨ A 15 2=13) ∧
      A 15 3=10 ∧ A 15 4=6 := by
    have l141 := hL 14 1
    have l142 := hL 14 2
    have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by decide)
    have lo142 : L 14 3=(A 14 2+L 14 2)/10 := hlow 14 2 (by decide)
    have lo143 : L 14 4=(A 14 3+L 14 3)/10 := hlow 14 3 (by decide)
    have hi142 : H 14 2=(A 14 2+H 14 3)/10 := hhigh 14 2 (by decide)
    have hi143 : H 14 3=(A 14 3+H 14 4)/10 := hhigh 14 3 (by decide)
    have hi144 : H 14 4=(A 14 4+H 14 5)/10 := hhigh 14 4 (by decide)
    have ev142 : A 15 2=(A 14 2+L 14 2)%10+(A 14 1+H 14 2)%10 :=
      heven 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
    have ev143 : A 15 3=(A 14 3+L 14 3)%10+(A 14 2+H 14 3)%10 :=
      heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
    have ev144 : A 15 4=(A 14 4+L 14 4)%10+(A 14 3+H 14 4)%10 :=
      heven 14 (Or.inr (Or.inl rfl)) 4 (by decide) (by decide)
    have cases14 : A 14 1=8 ∨ A 14 1=9 ∨ A 14 1=10 ∨ A 14 1=11 := by omega
    rcases cases14 with r8 | r9 | r10 | r11 <;> omega
  have row16 : A 16 3=13 ∧ A 16 4=10 ∧
      ((A 16 2=0 ∧ 9≤A 16 1 ∧ A 16 1≤16) ∨
       (A 16 2=1 ∧ (A 16 1=7 ∨ A 16 1=8))) := by
    have l152 := hL 15 2
    have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by decide)
    have lo153 : L 15 4=(A 15 3+L 15 3)/10 := hlow 15 3 (by decide)
    have lo154 : L 15 5=(A 15 4+L 15 4)/10 := hlow 15 4 (by decide)
    have hi153 : H 15 3=(A 15 3+H 15 4)/10 := hhigh 15 3 (by decide)
    have hi154 : H 15 4=(A 15 4+H 15 5)/10 := hhigh 15 4 (by decide)
    have sh1 : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+H 15 3)%10 := crop15 1 (by decide)
    have sh2 : A 16 2=(A 15 3+L 15 3)%10+(A 15 3+H 15 4)%10 := crop15 2 (by decide)
    have sh3 : A 16 3=(A 15 4+L 15 4)%10+(A 15 4+H 15 5)%10 := crop15 3 (by decide)
    rcases row15.1 with r4 | r5 | r6 | r7 | r13 <;> omega
  clear row12 row13 row14 row15
  rcases row16 with ⟨a163,a164,branch16⟩
  have l161 := hL 16 1
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by decide)
  have lo162 : L 16 3=(A 16 2+L 16 2)/10 := hlow 16 2 (by decide)
  have lo163 : L 16 4=(A 16 3+L 16 3)/10 := hlow 16 3 (by decide)
  have hi162 : H 16 2=(A 16 2+H 16 3)/10 := hhigh 16 2 (by decide)
  have hi163 : H 16 3=(A 16 3+H 16 4)/10 := hhigh 16 3 (by decide)
  have hi164 : H 16 4=(A 16 4+H 16 5)/10 := hhigh 16 4 (by decide)
  have ev162 : A 17 2=(A 16 2+L 16 2)%10+(A 16 1+H 16 2)%10 :=
    heven 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide) (by decide)
  have ev163 : A 17 3=(A 16 3+L 16 3)%10+(A 16 2+H 16 3)%10 :=
    heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide)
  have ev164 : A 17 4=(A 16 4+L 16 4)%10+(A 16 3+H 16 4)%10 :=
    heven 16 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide) (by decide)
  exact phase_sixteen_tail_scalar
    (A 16 1) (A 16 2) (L 16 1) (L 16 2) (L 16 3) (L 16 4)
    (H 16 2) (H 16 3) (H 16 4) (A 17 2) (A 17 3) (A 17 4)
    l161 (hL 16 2) lo161 lo162
    (by simpa only [a163] using lo163)
    (by simpa only [a164,h16] using hi164)
    (by simpa only [a163] using hi163) hi162 ev162
    (by simpa only [a163] using ev163)
    (by simpa only [a164,a163] using ev164) branch16

private theorem phase_twenty_terminal_scalar
    (u b c d h a e z y g f : Nat)
    (hu : u≤1) (hc : c≤1) (he : e≤1) (hg : g≤1)
    (hb : b=10+u) (hd : d=(b+c)/10) (hh : h=(10+0)/10)
    (ha : a=(10+d)%10+(b+h)%10)
    (hzero : z=0) (hz : z=(a+e)/10)
    (hy : y=(a+e)%10+a%10) (hf : f=(y+g)/10)
    (ht : 5=f+(y+1)%10) :
    a=2 ∧ e=0 ∧ y=4 ∧ b=10 ∧ u=0 := by
  have d1 : d=1 := by omega
  have h1 : h=1 := hh
  have aeq : a=2+u := by
    rw [ha,d1,h1,hb]
    have hm : (10+u+1)%10=u+1 := by omega
    rw [hm]
    omega
  have abounds : 2≤a ∧ a≤3 := by omega
  have small_of_zero (v : Nat) (hv : v/10=0) : v<10 := by omega
  have aeSmall : a+e<10 := small_of_zero (a+e) (hz.symm.trans hzero)
  have aeMod : (a+e)%10=a+e := Nat.mod_eq_of_lt aeSmall
  have aMod : a%10=a := Nat.mod_eq_of_lt (by omega)
  have yeq : y=2*a+e := by rw [hy,aeMod,aMod]; omega
  have ybounds : 4≤y ∧ y≤7 := by omega
  have f0 : f=0 := hf.trans (Nat.div_eq_of_lt (by omega))
  have yMod : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  have y4 : y=4 := by rw [f0,yMod] at ht; omega
  exact ⟨by omega,by omega,y4,by omega,by omega⟩

private theorem last_three_impossible
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18) (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (h17 : H 17 5=0) (h18 : H 18 5=0)
    (h19 : H 19 5=0) (h20 : H 20 5=1)
    (od172 : A 18 2=(A 17 2+L 17 2)%10+(A 17 2+H 17 3)%10)
    (od173 : A 18 3=(A 17 3+L 17 3)%10+(A 17 3+H 17 4)%10)
    (od174 : A 18 4=(A 17 4+L 17 4)%10+(A 17 4+H 17 5)%10)
    (ev183 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+H 18 3)%10)
    (ev184 : A 19 4=(A 18 4+L 18 4)%10+(A 18 3+H 18 4)%10)
    (od193 : A 20 3=(A 19 3+L 19 3)%10+(A 19 3+H 19 4)%10)
    (od194 : A 20 4=(A 19 4+L 19 4)%10+(A 19 4+H 19 5)%10)
    (ev204 : A 21 4=(A 20 4+L 20 4)%10+(A 20 3+H 20 4)%10)
    (term20 : 5=L 20 5+(A 20 4+1)%10)
    (exit19 : L 19 5=0) (exit21 : L 21 5=0)
    (start : (A 17 2=8 ∨ A 17 2=9) ∧ A 17 3=5 ∧ A 17 4=5) :
    False := by
  have l172 := hL 17 2
  have l173 := hL 17 3
  have lo172 : L 17 3=(A 17 2+L 17 2)/10 := hlow 17 2 (by decide)
  have lo173 : L 17 4=(A 17 3+L 17 3)/10 := hlow 17 3 (by decide)
  have hi173 : H 17 3=(A 17 3+H 17 4)/10 := hhigh 17 3 (by decide)
  have hi174 : H 17 4=(A 17 4+H 17 5)/10 := hhigh 17 4 (by decide)
  have row18 : A 18 3=10+L 17 3 ∧ A 18 4=10 := by omega
  have l183 := hL 18 3
  have lo183 : L 18 4=(A 18 3+L 18 3)/10 := hlow 18 3 (by decide)
  have hi184 : H 18 4=(A 18 4+H 18 5)/10 := hhigh 18 4 (by decide)
  have last19 : A 19 4=2 ∨ A 19 4=3 := by omega
  have l194 := hL 19 4
  have hi194 : H 19 4=(A 19 4+H 19 5)/10 := hhigh 19 4 (by decide)
  have lo194 : L 19 5=(A 19 4+L 19 4)/10 := hlow 19 4 (by decide)
  have l204 := hL 20 4
  have lo204 : L 20 5=(A 20 4+L 20 4)/10 := hlow 20 4 (by decide)
  have forced : A 19 4=2 ∧ L 19 4=0 ∧ A 20 4=4 ∧
      A 18 3=10 ∧ L 17 3=0 :=
    phase_twenty_terminal_scalar
      (L 17 3) (A 18 3) (L 18 3) (L 18 4) (H 18 4)
      (A 19 4) (L 19 4) (L 19 5) (A 20 4) (L 20 4) (L 20 5)
      l173 l183 l194 l204 row18.1 lo183
      (by simpa only [row18.2,h18] using hi184)
      (by simpa only [row18.2] using ev184) exit19 lo194
      (by simpa only [h19,Nat.add_zero] using od194) lo204 term20
  have large18 : 16≤A 18 2 ∧ A 18 2≤18 := by
    rcases start.1 with r8 | r9 <;> omega
  have l182 := hL 18 2
  have lo182 : L 18 3=(A 18 2+L 18 2)/10 := hlow 18 2 (by decide)
  have hi183 : H 18 3=(A 18 3+H 18 4)/10 := hhigh 18 3 (by decide)
  have first19 : 8≤A 19 3 ∧ A 19 3≤10 := by omega
  have l193 := hL 19 3
  have lo193 : L 19 4=(A 19 3+L 19 3)/10 := hlow 19 3 (by decide)
  have bounded20 := hA 20 3
  have large20 : 16≤A 20 3 ∧ A 20 3≤18 := by omega
  have l203 := hL 20 3
  have lo203 : L 20 4=(A 20 3+L 20 3)/10 := hlow 20 3 (by decide)
  have hi204 : H 20 4=(A 20 4+H 20 5)/10 := hhigh 20 4 (by decide)
  have last21 : 11≤A 21 4 ∧ A 21 4≤13 := by omega
  have lo214 : L 21 5=(A 21 4+L 21 4)/10 := hlow 21 4 (by decide)
  omega

private theorem five_tail_impossible
    (A L H : Nat → Nat → Nat)
    (hA : ∀ u i, A u i≤18)
    (hL : ∀ u i, L u i≤1)
    (hlow : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10)
    (hhigh : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10)
    (hend : ∀ u, H u 5=(rightFrameAt u).highIn)
    (hodd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10)
    (heven : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 →
      ∀ i, 1≤i → i≤4 →
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10)
    (crop15 : ∀ i, i≤3 →
      A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
        (A 15 (i+1)+H 15 (i+2))%10)
    (raw16 : A 16 4=10+L 15 5)
    (term20 : 5=L 20 5+(A 20 4+1)%10)
    (exit19 : L 19 5=0) (exit21 : L 21 5=0)
    (start : A 11 0=10 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5) :
    False := by
  have prof := row_seventeen_profile A L H hL hlow hhigh hend hodd heven crop15 raw16 start
  have l173 := hL 17 3
  have lo173 : L 17 4=(A 17 3+L 17 3)/10 := hlow 17 3 (by decide)
  have low174 : L 17 4=0 := by rcases prof.2 with p4 | p5 <;> omega
  have lowShift (u i : Nat) (hi : i≤3) :
      L u ((i+1)+1)=(A u (i+1)+L u (i+1))/10 :=
    hlow u (i+1) (by omega)
  have highShift (u i : Nat) (hi : i≤3) :
      H u (i+1)=(A u (i+1)+H u ((i+1)+1))/10 :=
    hhigh u (i+1) (by omega)
  have later := existingUpperTailSeventeenFiber
    (fun u i => A u (i+1)) (fun u i => L u (i+1)) (fun u i => H u (i+1))
    (fun u i => hA u (i+1)) (fun u i => hL u (i+1)) lowShift highShift
    (show H 17 5=0 from hend 17) (show H 18 5=0 from hend 18)
    (show H 19 5=0 from hend 19)
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide))
    (heven 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide))
    (hodd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide))
    term20 exit19 (Or.inr ⟨prof.1,low174⟩)
  have allowed : A 17 3=0 ∨ A 17 3=2 ∨ A 17 3=5 ∨ A 17 3=7 :=
    later.2 prof.1
  have selected : (A 17 2=8 ∨ A 17 2=9) ∧ A 17 3=5 ∧ A 17 4=5 := by
    rcases prof.2 with p4 | p5 <;> omega
  exact last_three_impossible A L H hA hL hlow hhigh
    (show H 17 5=0 from hend 17) (show H 18 5=0 from hend 18)
    (show H 19 5=0 from hend 19) (show H 20 5=1 from hend 20)
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    (hodd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide))
    (heven 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3 (by decide) (by decide))
    (heven 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide))
    (hodd 19 (Or.inr (Or.inr (Or.inr rfl))) 3 (by decide))
    (hodd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide))
    (heven 20 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 4 (by decide) (by decide))
    term20 exit19 exit21 selected

private theorem refined_early_rows
    (q e c d y z f a b : Nat)
    (he : e≤1) (hf : f≤1) (hy : y=10)
    (hc : c=(q+e)/10) (hd : d=(y+c)/10)
    (hz : z=(y+c)%10+y%10)
    (ha : a=3+d+(z+f)/10+(z+1)%10) (hb : b=5+d)
    (support : (q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) :
    c=1 ∧ d=1 ∧ z=1 ∧ a=6 ∧ b=6 := by
  have c1 : c=1 := by
    rcases support with s13 | s14 | s18 <;> omega
  have d1 : d=1 := by omega
  have z1 : z=1 := by omega
  have a6 : a=6 := by omega
  have b6 : b=6 := by omega
  exact ⟨c1,d1,z1,a6,b6⟩

private theorem refined_sixth_fiber
    (q e v f s Y t : Nat)
    (he : e≤1) (hf : f≤1) (hs : s≤1)
    (hv : v=(q+e)%10+(q+1)%10)
    (hnext : s=(v+f)/10)
    (hY : Y=(1+s)%10+v%10)
    (hne : Y≠10)
    (support : ((q=13 ∧ e=1) ∨ (q=14 ∧ e=0) ∨ q=18) ∧
      ((q=13 ∨ (q=18 ∧ e=0)) → t=1)) :
    (q=13 ∧ e=1 ∧ t=1) ∨ (q=14 ∧ e=0 ∧ f=1) ∨
      (q=18 ∧ e=0 ∧ t=1) := by
  rcases support.1 with s13 | s14 | s18
  · exact Or.inl ⟨s13.1,s13.2,support.2 (Or.inl s13.1)⟩
  · have v9 : v=9 := by omega
    have f1 : f=1 := by
      rcases existingCarry06BitCases s hs with s0 | s1 <;> omega
    exact Or.inr (Or.inl ⟨s14.1,s14.2,f1⟩)
  · have e0 : e=0 := by
      by_cases hz : e=0
      · exact hz
      · have e1 : e=1 := by omega
        have v18 : v=18 := by omega
        omega
    exact Or.inr (Or.inr ⟨s18,e0,support.2 (Or.inr ⟨s18,e0⟩)⟩)

/-- The phase-eleven suffix [10,6,6,2,5] is incompatible with the SAME
positive 304*k return. Width five is sufficient; no complete cap is enumerated. -/
theorem returning_phase_eleven_fifth_last_not_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 11 4=6) (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    capCell k R 11 5≠10 := by
  intro hx
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+5 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 3 (R 0).length 5 (by decide))
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤4) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤4) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 5=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+5)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have hlowEnd (u : Nat) : L u 5=exitCarry (Q u) (rightFrameAt u).lowIn := by
    change exitCarry ((Q u).take (j+5)) (rightFrameAt u).lowIn=_
    rw [←hlen u,List.take_length]
  have hlast (u : Nat) : (Q u).reverse.headD 0=A u 4 :=
    existingPhaseNineRefinementReverseHead (Q u) (j+4) (by rw [hlen])
  have hodd (u : Nat) (hu : u=11 ∨ u=13 ∨ u=17 ∨ u=19)
      (i : Nat) (hi : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10 := by
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> rfl
    have parity : ¬u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 3 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 i hi)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 4 i hi)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_assoc] using hs
  have heven (u : Nat) (hu : u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20)
      (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
      A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10 := by
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rfl
    have parity : u%2=0 := by
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step u (j+i) (Q u) (Q (u+1))
      (hedge u) (existingCarry06AnchorPositive 3 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 i hi4)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 4 i hi4)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,hj] using hs
  have crop15 (i : Nat) (hi : i≤3) :
      A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
        (A 15 (i+1)+H 15 (i+2))%10 := by
    have crop : (rightFrameAt 15).targetLeft.length=1 := rfl
    have parity : ¬15%2=0 := by decide
    have hj : j+(i+1)-1=j+i := by omega
    have hs := right_cap_interior_step 15 (j+(i+1)) (Q 15) (Q 16)
      (hedge 15) (existingCarry06AnchorPositive 3 (R 0).length (i+1) (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 (i+1) (by omega))
      (by rw [crop]; dsimp [j]; omega)
      (by rw [crop,hj,hlen] <;> exact existingCarry06TailLt j 4 i (by omega))
    simpa only [A,L,H,cell,crop,hj,parity,ite_false,Nat.add_assoc] using hs
  have raw16 : A 16 4=10+L 15 5 := by
    have he : exitCarry (Q 15) (rightFrameAt 15).lowIn≤1 :=
      exit_bound (Q 15) (rightFrameAt 15).lowIn (low_in_le 15) (hedge 15).1
    have fhi : (rightFrameAt 15).highIn=0 := rfl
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
          exitCarry (Q 15) (rightFrameAt 15).lowIn=1 := existingCarry06BitCases _ he
      rcases hb with hb | hb
      · simpa only [hb,ite_true,Nat.add_zero] using fl0
      · simpa only [hb,Nat.one_ne_zero,ite_false] using fl1
    have hwin : frameWindow (rightFrameAt 15) (Q 15)=
        window (Q 15) (rightFrameAt 15).lowIn 0
          [5+exitCarry (Q 15) (rightFrameAt 15).lowIn] [] [5] := by
      simp only [frameWindow,hpad,fh0,fh1,fr0,fr1,fhi,ite_self]
    have hraw : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=
        10+exitCarry (Q 15) (rightFrameAt 15).lowIn := by
      rw [hwin]
      have hh := existingPhaseNineRefinementOddRaw (Q 15) (rightFrameAt 15).lowIn 0
        (5+exitCarry (Q 15) (rightFrameAt 15).lowIn) 5
      exact hh.trans (existingCarry06RawFive (exitCarry (Q 15) (rightFrameAt 15).lowIn))
    have hout := (hedge 15).2.2.1
    change frameWindow (rightFrameAt 15) (Q 15)=
      (rightFrameAt 15).targetLeft++Q 16++[] at hout
    have hc : (rightFrameAt 15).targetLeft.length=1 := rfl
    have hj : (rightFrameAt 15).targetLeft.length+(j+4)=(Q 15).length := by
      rw [hc,hlen]
      exact existingCarry06CropLength j 4
    have hm := existingPhaseElevenMiddleGet (rightFrameAt 15).targetLeft (Q 16) []
      (j+4) (by rw [hlen] <;> exact existingCarry06TailLt j 4 4 (by decide))
    rw [hj] at hm
    have hh := congrArg (fun W : List Nat => W.getD (Q 15).length 0) hout
    have ht : (frameWindow (rightFrameAt 15) (Q 15)).getD (Q 15).length 0=A 16 4 :=
      hh.trans hm
    rw [hlowEnd]
    exact ht.symm.trans hraw
  have term20 : 5=L 20 5+(A 20 4+1)%10 := by
    have ht := NeutralNineCap.EightBulkEvenTerminalBoundary.even_edge_last_output 20 (periodicRow (304*k) R 20) (Q 21)
      (by rw [existingPhaseElevenWidth k R hk h 20]; omega) (hedge 20)
      (by rfl) (by rfl) (by change (Q 20).length=(Q 21).length; rw [hlen,hlen])
    change 5=0+exitCarry (Q 20) (rightFrameAt 20).lowIn+
      ((Q 20).reverse.headD 0+1)%10 at ht
    simpa only [Nat.zero_add,←hlowEnd 20,hlast 20] using ht
  have exit19 : L 19 5=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 19) (Q 19) (Q 20) 5
      (low_in_le 19) (hedge 19) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have exit21 : L 21 5=0 := by
    rw [hlowEnd]
    exact existingPhaseNineRefinementOddExit (rightFrameAt 21) (Q 21) (Q 22) 5
      (low_in_le 21) (hedge 21) (by rw [hlen,hlen])
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hcap (i : Nat) (hi : i≤4) : A 11 i=capCell k R 11 (5-i) := by
    have hb0 : (word 11).length=8 := (existingPhaseElevenPorts 11).1
    have hj : j+i=(word 11).length+((R 0).length-(5-i)) := by
      rw [hb0]
      exact existingCarry06CapIndex 3 (R 0).length 5 i (by decide) hw (by omega)
    change (word 11++periodicRow (304*k) R 11).getD (j+i) 0=
      (periodicRow (304*k) R 11).getD ((R 0).length-(5-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 11) (periodicRow (304*k) R 11)
      ((R 0).length-(5-i))
  exact five_tail_impossible A L H hA hL hlow hhigh hhighEnd
    hodd heven crop15 raw16 term20 exit19 exit21
    ⟨(hcap 0 (by decide)).trans hx,(hcap 1 (by decide)).trans ha,
      (hcap 2 (by decide)).trans hb,(hcap 3 (by decide)).trans hc,
      (hcap 4 (by decide)).trans hd⟩

/-- The upper-sixth alternatives sharpen under the SAME actual fifth-last ten:
the q=18 branch has entering low bit zero, and q=14 has phase-ten inlet one.
These are necessary correlated profiles, not realized histories. -/
theorem returning_phase_nine_ten_sixth_refined
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) :
    (capCell k R 9 6=13 ∧ sixthLastLowAtNine k R=1 ∧ fifthLastLowAtEleven k R=1) ∨
    (capCell k R 9 6=14 ∧ sixthLastLowAtNine k R=0 ∧ sixthLastLowAtTen k R=1) ∨
    (capCell k R 9 6=18 ∧ sixthLastLowAtNine k R=0 ∧ fifthLastLowAtEleven k R=1) := by
  let Q := fun u => fullRow k R u
  let j := 2+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+6 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 2 (R 0).length 6 (by decide))
  have hcap (u i : Nat) (hi : i≤5) : A u i=capCell k R u (6-i) := by
    have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(6-i)) := by
      rw [hb0]
      exact existingCarry06CapIndex 2 (R 0).length 6 i (by decide) hw
        (Nat.le_trans hi (by decide : 5≤6))
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(6-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(6-i))
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hlow (u i : Nat) (hi : i≤5) :
      L u (i+1)=(A u i+L u i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (u i : Nat) (hi : i≤5) :
      H u i=(A u i+H u (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn (j+i)
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have hhighEnd (u : Nat) : H u 6=(rightFrameAt u).highIn := by
    change exitCarry ((Q u).drop (j+6)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  have h9 : H 9 6=0 := by rw [hhighEnd] <;> rfl
  have h10 : H 10 6=1 := by rw [hhighEnd] <;> rfl
  have hodd9 (i : Nat) (hi : i≤5) :
      A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10 := by
    have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hparity : ¬9%2=0 := by decide
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_false,Nat.add_assoc]
      using hh
  have heven10 (i : Nat) (hi : 1≤i) (hi5 : i≤5) :
      A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10 := by
    have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hparity : 10%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 2 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 i hi5)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 i hi5)
    simpa only [A,L,H,cell,hcrop,Nat.sub_zero,hparity,ite_true,hj] using hh
  have cap92 : A 9 2=capCell k R 9 4 := hcap 9 2 (by decide)
  have cap93 : A 9 3=capCell k R 9 3 := hcap 9 3 (by decide)
  have cap94 : A 9 4=capCell k R 9 2 := hcap 9 4 (by decide)
  have cap95 : A 9 5=capCell k R 9 1 := hcap 9 5 (by decide)
  have start : A 9 2=6 ∧ A 9 3=10 ∧ A 9 4=10 ∧ A 9 5=6 :=
    ⟨cap92.trans ha,cap93.trans hb,cap94.trans hc,cap95.trans hd⟩
  have l92 : L 9 2≤1 := hL 9 2
  have l93 : L 9 3≤1 := hL 9 3
  have l94 : L 9 4≤1 := hL 9 4
  have l95 : L 9 5≤1 := hL 9 5
  have lo90 : L 9 1=(A 9 0+L 9 0)/10 := hlow 9 0 (by decide)
  have lo91 : L 9 2=(A 9 1+L 9 1)/10 := hlow 9 1 (by decide)
  have lo92 : L 9 3=(A 9 2+L 9 2)/10 := hlow 9 2 (by decide)
  have lo93 : L 9 4=(A 9 3+L 9 3)/10 := hlow 9 3 (by decide)
  have lo94 : L 9 5=(A 9 4+L 9 4)/10 := hlow 9 4 (by decide)
  have hi91 : H 9 1=(A 9 1+H 9 2)/10 := hhigh 9 1 (by decide)
  have hi92 : H 9 2=(A 9 2+H 9 3)/10 := hhigh 9 2 (by decide)
  have hi93 : H 9 3=(A 9 3+H 9 4)/10 := hhigh 9 3 (by decide)
  have hi94 : H 9 4=(A 9 4+H 9 5)/10 := hhigh 9 4 (by decide)
  have hi95 : H 9 5=(A 9 5+H 9 6)/10 := hhigh 9 5 (by decide)
  have od90 : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+H 9 1)%10 :=
    hodd9 0 (by decide)
  have od91 : A 10 1=(A 9 1+L 9 1)%10+(A 9 1+H 9 2)%10 :=
    hodd9 1 (by decide)
  have od92 : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 3)%10 :=
    hodd9 2 (by decide)
  have od93 : A 10 3=(A 9 3+L 9 3)%10+(A 9 3+H 9 4)%10 :=
    hodd9 3 (by decide)
  have od94 : A 10 4=(A 9 4+L 9 4)%10+(A 9 4+H 9 5)%10 :=
    hodd9 4 (by decide)
  have od95 : A 10 5=(A 9 5+L 9 5)%10+(A 9 5+H 9 6)%10 :=
    hodd9 5 (by decide)
  have reverse9 : H 9 2=0 ∧ H 9 3=1 :=
    existingSixth03ReverseNine (A 9 2) (A 9 3) (A 9 4) (A 9 5)
      (H 9 6) (H 9 2) (H 9 3) (H 9 4) (H 9 5)
      start h9 hi92 hi93 hi94 hi95
  have reverse91 : H 9 1=A 9 1/10 := by
    simpa only [reverse9.1,Nat.add_zero] using hi91
  have row10 : A 10 2=13+L 9 2 ∧ A 10 3=1 ∧ A 10 4=1 ∧ A 10 5=13 :=
    existingSixth03RowTen (A 9 2) (A 9 3) (A 9 4) (A 9 5) (H 9 6)
      (L 9 2) (L 9 3) (L 9 4) (L 9 5)
      (H 9 2) (H 9 3) (H 9 4) (H 9 5)
      (A 10 2) (A 10 3) (A 10 4) (A 10 5)
      start h9 l92 l93 l94 lo92 lo93 lo94 hi92 hi93 hi94 hi95
      od92 od93 od94 od95
  have l102 : L 10 2≤1 := hL 10 2
  have l103 : L 10 3≤1 := hL 10 3
  have l104 : L 10 4≤1 := hL 10 4
  have l105 : L 10 5≤1 := hL 10 5
  have lo100 : L 10 1=(A 10 0+L 10 0)/10 := hlow 10 0 (by decide)
  have lo101 : L 10 2=(A 10 1+L 10 1)/10 := hlow 10 1 (by decide)
  have lo102 : L 10 3=(A 10 2+L 10 2)/10 := hlow 10 2 (by decide)
  have lo103 : L 10 4=(A 10 3+L 10 3)/10 := hlow 10 3 (by decide)
  have lo104 : L 10 5=(A 10 4+L 10 4)/10 := hlow 10 4 (by decide)
  have hi101 : H 10 1=(A 10 1+H 10 2)/10 := hhigh 10 1 (by decide)
  have hi102 : H 10 2=(A 10 2+H 10 3)/10 := hhigh 10 2 (by decide)
  have hi103 : H 10 3=(A 10 3+H 10 4)/10 := hhigh 10 3 (by decide)
  have hi104 : H 10 4=(A 10 4+H 10 5)/10 := hhigh 10 4 (by decide)
  have hi105 : H 10 5=(A 10 5+H 10 6)/10 := hhigh 10 5 (by decide)
  have ev101 : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+H 10 1)%10 :=
    heven10 1 (by decide) (by decide)
  have ev102 : A 11 2=(A 10 2+L 10 2)%10+(A 10 1+H 10 2)%10 :=
    heven10 2 (by decide) (by decide)
  have ev103 : A 11 3=(A 10 3+L 10 3)%10+(A 10 2+H 10 3)%10 :=
    heven10 3 (by decide) (by decide)
  have ev104 : A 11 4=(A 10 4+L 10 4)%10+(A 10 3+H 10 4)%10 :=
    heven10 4 (by decide) (by decide)
  have ev105 : A 11 5=(A 10 5+L 10 5)%10+(A 10 4+H 10 5)%10 :=
    heven10 5 (by decide) (by decide)
  have high105 : H 10 5=1 := by
    simpa only [row10.2.2.2,h10] using hi105
  have high104 : H 10 4=0 := by
    simpa only [row10.2.2.1,high105] using hi104
  have high103 : H 10 3=0 := by
    simpa only [row10.2.1,high104] using hi103
  have reverse10 : H 10 2=1 := by
    rw [hi102,row10.1,high103,Nat.add_zero]
    exact existingUpperTailThirteenCarry (L 9 2) l92
  have reverse101 : H 10 1=(A 10 1+1)/10 := by
    simpa only [reverse10] using hi101
  have row11Trace :
      A 11 2=3+L 9 2+L 10 2+(A 10 1+1)%10 ∧
      A 11 3=5+L 9 2 ∧ A 11 4=2 ∧ A 11 5=5 :=
    existingSixth03RowEleven (A 10 2) (L 9 2) (A 10 3) (A 10 4) (A 10 5)
      (H 10 6) (L 10 2) (L 10 3) (L 10 4) (L 10 5)
      (H 10 2) (H 10 3) (H 10 4) (H 10 5)
      (A 11 2) (A 11 3) (A 11 4) (A 11 5) (A 10 1)
      row10 h10 l102 l103 l104 l105 lo102 lo103 lo104
      hi102 hi103 hi104 hi105 ev102 ev103 ev104 ev105 l92
  have rowa : A 11 2=3+L 9 2+(A 10 1+L 10 1)/10+(A 10 1+1)%10 := by
    simpa only [lo101] using row11Trace.1
  have row11 : A 11 3=5+L 9 2 ∧ A 11 4=2 ∧ A 11 5=5 := row11Trace.2
  have oddq : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+A 9 1/10)%10 := by
    simpa only [reverse91] using od90
  have oddy : A 10 1=(A 9 1+L 9 1)%10+A 9 1%10 := by
    simpa only [reverse9.1,Nat.add_zero] using od91
  have evenp : A 11 1=(A 10 1+L 10 1)%10+(A 10 0+(A 10 1+1)/10)%10 := by
    simpa only [reverse101] using ev101
  have lo111 : L 11 2=(A 11 1+L 11 1)/10 := hlow 11 1 (by decide)
  have cy : A 9 1=capCell k R 9 5 := hcap 9 1 (by decide)
  have cq : A 9 0=capCell k R 9 6 := hcap 9 0 (by decide)
  have cc : L 9 1=fifthLastLowAtNine k R := by
    have hj : j+1=3+(R 0).length := Nat.add_right_comm 2 (R 0).length 1
    change lowAt (Q 9) (rightFrameAt 9).lowIn (j+1)=
      lowAt (Q 9) (rightFrameAt 9).lowIn (3+(R 0).length)
    rw [hj]
  have ce : L 9 0=sixthLastLowAtNine k R := rfl
  have cf : L 10 0=sixthLastLowAtTen k R := rfl
  have ct : L 11 1=fifthLastLowAtEleven k R := by
    have hj : j+1=3+(R 0).length := Nat.add_right_comm 2 (R 0).length 1
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+1)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (3+(R 0).length)
    rw [hj]
  have cap112 : A 11 2=capCell k R 11 4 := hcap 11 2 (by decide)
  have cap113 : A 11 3=capCell k R 11 3 := hcap 11 3 (by decide)
  have cap114 : A 11 4=capCell k R 11 2 := hcap 11 4 (by decide)
  have cap115 : A 11 5=capCell k R 11 1 := hcap 11 5 (by decide)
  have low112 : L 11 2=fourthLastLowAtEleven k R := by
    have hj : j+2=4+(R 0).length := Nat.add_right_comm 2 (R 0).length 2
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+2)=
      lowAt (Q 11) (rightFrameAt 11).lowIn (4+(R 0).length)
    rw [hj]
  have hyA : A 9 1=10 := cy.trans hy
  have old := returning_phase_nine_upper_sixth_profile k R hk h hw ha hb hc hd
  have support :
      ((A 9 0=13 ∧ L 9 0=1) ∨ (A 9 0=14 ∧ L 9 0=0) ∨ A 9 0=18) ∧
      ((A 9 0=13 ∨ (A 9 0=18 ∧ L 9 0=0)) → L 11 1=1) := by
    simpa only [←cq,←ce,←ct] using old.1 hy
  have l90 := hL 9 0
  have l100 := hL 10 0
  have l101 := hL 10 1
  have early := refined_early_rows
    (A 9 0) (L 9 0) (L 9 1) (L 9 2) (A 9 1) (A 10 1) (L 10 1)
    (A 11 2) (A 11 3) l90 l101 hyA lo90 lo91 oddy rowa row11.1 support.1
  have low91 : L 9 1=1 := early.1
  have low92 : L 9 2=1 := early.2.1
  have y10 : A 10 1=1 := early.2.2.1
  have row112 : A 11 2=6 := early.2.2.2.1
  have row113 : A 11 3=6 := early.2.2.2.2
  have neq : A 11 1≠10 := by
    have no := returning_phase_eleven_fifth_last_not_ten k R hk h
      (Nat.le_trans (by decide : 5≤6) hw)
      (cap112.symm.trans row112) (cap113.symm.trans row113)
      (cap114.symm.trans row11.2.1) (cap115.symm.trans row11.2.2)
    simpa only [hcap 11 1 (by decide)] using no
  have vEq : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
    simpa only [hyA] using oddq
  have yEq : A 11 1=(1+L 10 1)%10+A 10 0%10 := by
    simpa only [y10,Nat.add_zero] using evenp
  have result := refined_sixth_fiber
    (A 9 0) (L 9 0) (A 10 0) (L 10 0) (L 10 1) (A 11 1) (L 11 1)
    l90 l100 l101 vEq lo100 yEq neq support
  simpa only [cq,ce,cf,ct] using result

#print axioms returning_phase_eleven_fifth_last_not_ten
#print axioms returning_phase_nine_ten_sixth_refined
end NeutralNineCap.EightBulkUpperTailTenRefinement
