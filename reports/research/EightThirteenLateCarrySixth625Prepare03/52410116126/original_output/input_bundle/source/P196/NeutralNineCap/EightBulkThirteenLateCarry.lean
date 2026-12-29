import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! A new q13 carry restriction on one SAME positive 304*k return.
The phase-eleven suffix [9,6,6,2,5] with its actual entering low bit one
forces the phase-twelve fifth-last entering bit zero. Its q13 consumer
excludes phase-nine seventh values13 and18 and retains boundary inlet bits.
No complete-cap census, occurrence premise, or alternative history is used.

SOURCE_ONLY_UNCOMPILED. Only the accepted Sixth/Carry dependency chain is
imported. A direct 32-case specialization removes the pending UpperTail
private supplier; it does not claim novelty for the general obstruction.
The accepted Seventh lower bound may be combined externally; this module
does not assert that its surviving numerical possibilities are realizable.
-/
namespace NeutralNineCap.EightBulkThirteenLateCarry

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
set_option maxRecDepth 1000

macro "existingQ13SeventeenFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.phase_seventeen_penult_twenty_fiber))

macro "existingQ13ZeroPrefixFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.zero_prefix_sixth_fiber))

macro "existingQ13ThirteenCarry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineSixthProfile
    `NeutralNineCap.EightBulkPhaseNineSixthProfile.sixth03_thirteen_carry))

/-- The actual phase-twelve entering carry at full-row index3+w. -/
def fifthLastLowAtTwelve (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 12) (rightFrameAt 12).lowIn (3+(R 0).length)

/-- The actual phase-nine entering carry at full-row index1+w. -/
def seventhLastLowAtNineQ13 (k : Nat) (R : Nat → List Nat) : Nat :=
  lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length)

private theorem q13_small_carry (a b c : Nat)
    (ha : a≤8) (hb : b≤1) (hc : c=(a+b)/10) : c=0 := by
  omega

private theorem q13_large_carry (a b c : Nat)
    (ha : 10≤a) (ha18 : a≤18) (hb : b≤1)
    (hc : c=(a+b)/10) : c=1 := by
  omega

private theorem q13_odd_four (l r : Nat)
    (hl : l≤1) (hr : r=(4+l)%10+4) : r=8+l := by
  omega

private theorem q13_ten_bit_image (l r : Nat)
    (hl : l≤1) (hr : r=(10+l)%10) : r=l := by
  omega

private theorem q13_shifted_row17 (a b d f r v m c z : Nat)
    (ha : a≤1) (hb : b≤1) (hd : d≤1) (hf : f≤1)
    (hr : r=(14+(8+a+b)/10)%10+(8+a+1)%10)
    (hv : v=(r+d)/10)
    (hm : m=(r+d)%10+(r+1)%10)
    (hc : c=(v+(m+f)/10)%10+m%10)
    (hz : z=3+(v+1)%10) :
    z=4 ∨ (z=5 ∧ (c=8 ∨ c=9)) := by
  have aa : a=0 ∨ a=1 := by omega
  rcases aa with a0 | a1
  · have r13 : r=13 := by omega
    have v1 : v=1 := by omega
    have mm : m=7+d := by omega
    have c89 : c=8 ∨ c=9 := by omega
    have z5 : z=5 := by omega
    exact Or.inr ⟨z5,c89⟩
  · have rr : r=4+b := by omega
    have v0 : v=0 := by omega
    exact Or.inl (by omega)

private theorem nine_tail_one_row17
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
    (start : A 11 0=9 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5)
    (inlet11 : L 11 0=1) (inlet12 : L 12 0=1) :
    A 17 4=5 ∧ (A 17 3=4 ∨ (A 17 3=5 ∧ (A 17 2=8 ∨ A 17 2=9))) := by
  rcases start with ⟨r110,r111,r112,r113,r114⟩
  have h115 : H 11 5=0 := hend 11
  have h114 : H 11 4=0 := by
    simpa only [r114,h115] using hhigh 11 4 (by decide)
  have h113 : H 11 3=0 := by
    simpa only [r113,h114] using hhigh 11 3 (by decide)
  have h112 : H 11 2=0 := by
    simpa only [r112,h113] using hhigh 11 2 (by decide)
  have h111 : H 11 1=0 := by
    simpa only [r111,h112] using hhigh 11 1 (by decide)
  have l111 : L 11 1=1 := by
    simpa only [r110,inlet11] using hlow 11 0 (by decide)
  have l112 : L 11 2=0 := by
    simpa only [r111,l111] using hlow 11 1 (by decide)
  have l113 : L 11 3=0 := by
    simpa only [r112,l112] using hlow 11 2 (by decide)
  have l114 : L 11 4=0 := by
    simpa only [r113,l113] using hlow 11 3 (by decide)
  have r120 : A 12 0=9 := by
    simpa only [r110,inlet11,h111] using hodd 11 (Or.inl rfl) 0 (by decide)
  have r121 : A 12 1=13 := by
    simpa only [r111,l111,h112] using hodd 11 (Or.inl rfl) 1 (by decide)
  have r122 : A 12 2=12 := by
    simpa only [r112,l112,h113] using hodd 11 (Or.inl rfl) 2 (by decide)
  have r123 : A 12 3=4 := by
    simpa only [r113,l113,h114] using hodd 11 (Or.inl rfl) 3 (by decide)
  have r124 : A 12 4=10 := by
    simpa only [r114,l114,h115] using hodd 11 (Or.inl rfl) 4 (by decide)
  have h125 : H 12 5=1 := hend 12
  have h124 : H 12 4=1 := by
    simpa only [r124,h125] using hhigh 12 4 (by decide)
  have h123 : H 12 3=0 := by
    simpa only [r123,h124] using hhigh 12 3 (by decide)
  have h122 : H 12 2=1 := by
    simpa only [r122,h123] using hhigh 12 2 (by decide)
  have h121 : H 12 1=1 := by
    simpa only [r121,h122] using hhigh 12 1 (by decide)
  have l121 : L 12 1=1 := by
    simpa only [r120,inlet12] using hlow 12 0 (by decide)
  have l122 : L 12 2=1 := by
    simpa only [r121,l121] using hlow 12 1 (by decide)
  have l123 : L 12 3=1 := by
    simpa only [r122,l122] using hlow 12 2 (by decide)
  have l124 : L 12 4=0 := by
    simpa only [r123,l123] using hlow 12 3 (by decide)
  have r131 : A 13 1=4 := by
    simpa only [r121,l121,r120,h121] using heven 12 (Or.inl rfl) 1 (by decide) (by decide)
  have r132 : A 13 2=7 := by
    simpa only [r122,l122,r121,h122] using heven 12 (Or.inl rfl) 2 (by decide) (by decide)
  have r133 : A 13 3=7 := by
    simpa only [r123,l123,r122,h123] using heven 12 (Or.inl rfl) 3 (by decide) (by decide)
  have r134 : A 13 4=5 := by
    simpa only [r124,l124,r123,h124] using heven 12 (Or.inl rfl) 4 (by decide) (by decide)
  have h135 : H 13 5=0 := hend 13
  have h134 : H 13 4=0 := by
    simpa only [r134,h135] using hhigh 13 4 (by decide)
  have h133 : H 13 3=0 := by
    simpa only [r133,h134] using hhigh 13 3 (by decide)
  have h132 : H 13 2=0 := by
    simpa only [r132,h133] using hhigh 13 2 (by decide)
  have l132 : L 13 2=0 :=
    q13_small_carry (A 13 1) (L 13 1) (L 13 2)
      (by rw [r131]; decide) (hL 13 1) (hlow 13 1 (by decide))
  have l133 : L 13 3=0 := by
    simpa only [r132,l132] using hlow 13 2 (by decide)
  have l134 : L 13 4=0 := by
    simpa only [r133,l133] using hlow 13 3 (by decide)
  have r141 : A 14 1=8+L 13 1 :=
    q13_odd_four (L 13 1) (A 14 1) (hL 13 1)
      (by simpa only [r131,h132,Nat.add_zero] using
        hodd 13 (Or.inr (Or.inl rfl)) 1 (by decide))
  have r142 : A 14 2=14 := by
    simpa only [r132,l132,h133] using hodd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have r143 : A 14 3=14 := by
    simpa only [r133,l133,h134] using hodd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
  have r144 : A 14 4=10 := by
    simpa only [r134,l134,h135] using hodd 13 (Or.inr (Or.inl rfl)) 4 (by decide)
  have h145 : H 14 5=0 := hend 14
  have h144 : H 14 4=1 := by
    simpa only [r144,h145] using hhigh 14 4 (by decide)
  have h143 : H 14 3=1 := by
    simpa only [r143,h144] using hhigh 14 3 (by decide)
  have h142 : H 14 2=1 := by
    simpa only [r142,h143] using hhigh 14 2 (by decide)
  have lo141 : L 14 2=(A 14 1+L 14 1)/10 := hlow 14 1 (by decide)
  have l143 : L 14 3=1 :=
    q13_large_carry (A 14 2) (L 14 2) (L 14 3)
      (by rw [r142]; decide) (by rw [r142]; decide) (hL 14 2)
      (hlow 14 2 (by decide))
  have l144 : L 14 4=1 := by
    simpa only [r143,l143] using hlow 14 3 (by decide)
  have r152 : A 15 2=(14+(8+L 13 1+L 14 1)/10)%10+(8+L 13 1+1)%10 := by
    simpa only [r142,lo141,r141,h142] using
      heven 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
  have r153 : A 15 3=10 := by
    simpa only [r143,l143,r142,h143] using
      heven 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
  have r154 : A 15 4=6 := by
    simpa only [r144,l144,r143,h144] using
      heven 14 (Or.inr (Or.inl rfl)) 4 (by decide) (by decide)
  have h155 : H 15 5=0 := hend 15
  have h154 : H 15 4=0 := by
    simpa only [r154,h155] using hhigh 15 4 (by decide)
  have h153 : H 15 3=1 := by
    simpa only [r153,h154] using hhigh 15 3 (by decide)
  have lo152 : L 15 3=(A 15 2+L 15 2)/10 := hlow 15 2 (by decide)
  have l154 : L 15 4=1 :=
    q13_large_carry (A 15 3) (L 15 3) (L 15 4)
      (by rw [r153]; decide) (by rw [r153]; decide) (hL 15 3)
      (hlow 15 3 (by decide))
  have l155 : L 15 5=0 := by
    simpa only [r154,l154] using hlow 15 4 (by decide)
  have r161 : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+1)%10 := by
    simpa only [h153] using crop15 1 (by decide)
  have r162 : A 16 2=L 15 3 :=
    q13_ten_bit_image (L 15 3) (A 16 2) (hL 15 3)
      (by simpa only [r153,h154,Nat.add_zero] using crop15 2 (by decide))
  have r162eq : A 16 2=(A 15 2+L 15 2)/10 := r162.trans lo152
  have r163 : A 16 3=13 := by
    simpa only [r154,l154,h155] using crop15 3 (by decide)
  have r164 : A 16 4=10 := by simpa only [l155] using raw16
  have h165 : H 16 5=1 := hend 16
  have h164 : H 16 4=1 := by
    simpa only [r164,h165] using hhigh 16 4 (by decide)
  have h163 : H 16 3=1 := by
    simpa only [r163,h164] using hhigh 16 3 (by decide)
  have vsmall : A 16 2≤8 := by
    rw [r162]
    exact Nat.le_trans (hL 15 3) (by decide)
  have h162 : H 16 2=0 :=
    q13_small_carry (A 16 2) (H 16 3) (H 16 2) vsmall
      (by rw [h163]; decide) (hhigh 16 2 (by decide))
  have l163 : L 16 3=0 :=
    q13_small_carry (A 16 2) (L 16 2) (L 16 3) vsmall
      (hL 16 2) (hlow 16 2 (by decide))
  have l164 : L 16 4=1 := by
    simpa only [r163,l163] using hlow 16 3 (by decide)
  have lo161 : L 16 2=(A 16 1+L 16 1)/10 := hlow 16 1 (by decide)
  have r172 : A 17 2=(A 16 2+(A 16 1+L 16 1)/10)%10+A 16 1%10 := by
    simpa only [lo161,h162,Nat.add_zero] using
      heven 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide) (by decide)
  have r173 : A 17 3=3+(A 16 2+1)%10 := by
    simpa only [r163,l163,h163] using
      heven 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide)
  have r174 : A 17 4=5 := by
    simpa only [r164,l164,r163,h164] using
      heven 16 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide) (by decide)
  exact ⟨r174,q13_shifted_row17
    (L 13 1) (L 14 1) (L 15 2) (L 16 1)
    (A 15 2) (A 16 2) (A 16 1) (A 17 2) (A 17 3)
    (hL 13 1) (hL 14 1) (hL 15 2) (hL 16 1)
    r152 r162eq r161 r172 r173⟩

/- This bounded specialization removes the pending UpperTail private dependency.
It is the [8/9,5,5] case of that earlier local argument, not a new claim
about the general phase-seventeen obstruction. -/
private def q13TerminalPair (c a f b g : Nat) : Nat × Nat :=
  let l := (c+a)/10
  let X := (c+a)%10+c%10
  let Z := 10+l
  let m := (X+f)/10
  let d := 1+(Z+1)%10
  let Y := (Z+m)%10+(X+1)%10
  let v := (Y+b)/10
  let E := (d+v)%10+d%10
  let P := (Y+b)%10+Y%10
  let w := (P+g)/10
  ((E+w)/10+(E+1)%10, (E+w)%10+P%10)

private theorem q13_terminal_certificate :
    ∀ c a f b g : Fin 2,
      (q13TerminalPair (8+c.val) a.val f.val b.val g.val).1=5 →
      10≤(q13TerminalPair (8+c.val) a.val f.val b.val g.val).2 := by
  unfold q13TerminalPair
  decide

private theorem q13_terminal_scalar
    (c a f b g l X Z m d Y v E P w last : Nat)
    (hc : c=8 ∨ c=9)
    (ha : a≤1) (hf : f≤1) (hb : b≤1) (hg : g≤1)
    (hl : l=(c+a)/10)
    (hX : X=(c+a)%10+c%10)
    (hZ : Z=10+l)
    (hm : m=(X+f)/10)
    (hd : d=1+(Z+1)%10)
    (hY : Y=(Z+m)%10+(X+1)%10)
    (hv : v=(Y+b)/10)
    (hE : E=(d+v)%10+d%10)
    (hP : P=(Y+b)%10+Y%10)
    (hw : w=(P+g)/10)
    (hlast : last=(E+w)%10+P%10)
    (hterm : (E+w)/10+(E+1)%10=5)
    (hsmall : last≤9) : False := by
  have dc : c-8<2 := by rcases hc with rfl | rfl <;> decide
  have cc : 8+(c-8)=c := by rcases hc with rfl | rfl <;> decide
  have checked := q13_terminal_certificate
    ⟨c-8,dc⟩ ⟨a,by omega⟩ ⟨f,by omega⟩ ⟨b,by omega⟩ ⟨g,by omega⟩
  have core : (q13TerminalPair c a f b g).1=5 →
      10≤(q13TerminalPair c a f b g).2 := by
    simpa only [cc] using checked
  have pair : q13TerminalPair c a f b g=((E+w)/10+(E+1)%10,last) := by
    dsimp only [q13TerminalPair]
    rw [←hl,←hX,←hZ,←hm,←hd,←hY,←hv,←hE,←hP,←hw,←hlast] <;> rfl
  rw [pair] at core
  have big : 10≤last := core hterm
  exact (by decide : ¬(10≤9)) (Nat.le_trans big hsmall)

private theorem q13_odd_five (l r : Nat)
    (hl : l≤1) (hr : r=(5+l)%10+5) : r=10+l := by
  omega

private theorem q13_ten_shift (l r : Nat)
    (hl : l≤1) (hr : r=1+(10+l+1)%10) : r=2+l := by
  omega

private theorem q13_small_odd_bound (d v E : Nat)
    (hd : d≤3) (hv : v≤1)
    (hE : E=(d+v)%10+d%10) : E≤8 := by
  omega

private theorem q13_zero_exit_bound (x l : Nat) (hx : (x+l)/10=0) :
    x≤9 := by
  omega

private theorem q13_last_three_specialization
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
    (_exit19 : L 19 5=0) (exit21 : L 21 5=0)
    (start : (A 17 2=8 ∨ A 17 2=9) ∧ A 17 3=5 ∧ A 17 4=5) :
    False := by
  have h174 : H 17 4=0 := by
    simpa only [start.2.2,h17] using hhigh 17 4 (by decide)
  have h173 : H 17 3=0 := by
    simpa only [start.2.1,h174] using hhigh 17 3 (by decide)
  have l174 : L 17 4=0 :=
    q13_small_carry (A 17 3) (L 17 3) (L 17 4)
      (by rw [start.2.1]; decide) (hL 17 3) (hlow 17 3 (by decide))
  have r182 : A 18 2=(A 17 2+L 17 2)%10+A 17 2%10 := by
    simpa only [h173,Nat.add_zero] using od172
  have r183 : A 18 3=10+L 17 3 :=
    q13_odd_five (L 17 3) (A 18 3) (hL 17 3)
      (by simpa only [start.2.1,h174,Nat.add_zero] using od173)
  have r184 : A 18 4=10 := by
    simpa only [start.2.2,l174,h17] using od174
  have h184 : H 18 4=1 := by
    simpa only [r184,h18] using hhigh 18 4 (by decide)
  have large183 : 10≤A 18 3 := by rw [r183]; omega
  have h183 : H 18 3=1 :=
    q13_large_carry (A 18 3) (H 18 4) (H 18 3)
      large183 (hA 18 3) (by rw [h184]; decide) (hhigh 18 3 (by decide))
  have l184 : L 18 4=1 :=
    q13_large_carry (A 18 3) (L 18 3) (L 18 4)
      large183 (hA 18 3) (hL 18 3) (hlow 18 3 (by decide))
  have r193 : A 19 3=(A 18 3+L 18 3)%10+(A 18 2+1)%10 := by
    simpa only [h183] using ev183
  have r194 : A 19 4=1+(A 18 3+1)%10 := by
    simpa only [r184,l184,h184] using ev184
  have dform : A 19 4=2+L 17 3 :=
    q13_ten_shift (L 17 3) (A 19 4) (hL 17 3)
      (by simpa only [r183] using r194)
  have dsmall : A 19 4≤3 := by
    rw [dform]
    exact Nat.add_le_add_left (hL 17 3) 2
  have h194 : H 19 4=0 :=
    q13_small_carry (A 19 4) (H 19 5) (H 19 4)
      (Nat.le_trans dsmall (by decide)) (by rw [h19]; decide) (hhigh 19 4 (by decide))
  have r203 : A 20 3=(A 19 3+L 19 3)%10+A 19 3%10 := by
    simpa only [h194,Nat.add_zero] using od193
  have r204 : A 20 4=(A 19 4+L 19 4)%10+A 19 4%10 := by
    simpa only [h19,Nat.add_zero] using od194
  have Esmall : A 20 4≤8 :=
    q13_small_odd_bound (A 19 4) (L 19 4) (A 20 4)
      dsmall (hL 19 4) r204
  have h204 : H 20 4=0 :=
    q13_small_carry (A 20 4) (H 20 5) (H 20 4)
      Esmall (by rw [h20]; decide) (hhigh 20 4 (by decide))
  have r214 : A 21 4=(A 20 4+L 20 4)%10+A 20 3%10 := by
    simpa only [h204,Nat.add_zero] using ev204
  have lo204 : L 20 5=(A 20 4+L 20 4)/10 := hlow 20 4 (by decide)
  have lo214 : L 21 5=(A 21 4+L 21 4)/10 := hlow 21 4 (by decide)
  have lastSmall : A 21 4≤9 :=
    q13_zero_exit_bound (A 21 4) (L 21 4) (lo214.symm.trans exit21)
  exact q13_terminal_scalar
    (A 17 2) (L 17 2) (L 18 2) (L 19 3) (L 20 3)
    (L 17 3) (A 18 2) (A 18 3) (L 18 3) (A 19 4) (A 19 3)
    (L 19 4) (A 20 4) (A 20 3) (L 20 4) (A 21 4)
    start.1 (hL 17 2) (hL 18 2) (hL 19 3) (hL 20 3)
    (hlow 17 2 (by decide)) r182 r183 (hlow 18 2 (by decide))
    r194 r193 (hlow 19 3 (by decide)) r204 r203 (hlow 20 3 (by decide))
    r214 (by simpa only [lo204] using term20.symm) lastSmall

private theorem nine_tail_low_twelve_zero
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
    (start : A 11 0=9 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5) (inlet11 : L 11 0=1) :
    L 12 0=0 := by
  have cases12 : L 12 0=0 ∨ L 12 0=1 :=
    existingCarry06BitCases (L 12 0) (hL 12 0)
  rcases cases12 with zero12 | one12
  · exact zero12
  · exfalso
    have prof := nine_tail_one_row17 A L H hL hlow hhigh hend hodd heven crop15 raw16
      start inlet11 one12
    have small17 : A 17 3≤8 := by
      rcases prof.2 with p4 | p5
      · rw [p4]
        decide
      · rw [p5.1]
        decide
    have low174 : L 17 4=0 :=
      q13_small_carry (A 17 3) (L 17 3) (L 17 4) small17
        (hL 17 3) (hlow 17 3 (by decide))
    have lowShift (u i : Nat) (hi : i≤3) :
        L u ((i+1)+1)=(A u (i+1)+L u (i+1))/10 :=
      hlow u (i+1) (by omega)
    have highShift (u i : Nat) (hi : i≤3) :
        H u (i+1)=(A u (i+1)+H u ((i+1)+1))/10 :=
      hhigh u (i+1) (by omega)
    have later := existingQ13SeventeenFiber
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
      rcases prof.2 with p4 | p5
      · have no : ¬(4=0 ∨ 4=2 ∨ 4=5 ∨ 4=7) := by decide
        exact False.elim (no (by simpa only [p4] using allowed))
      · exact ⟨p5.2,p5.1,prof.1⟩
    exact q13_last_three_specialization A L H hA hL hlow hhigh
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

/-- A phase-eleven ninth fifth-last cell with entering carry one forces
zero at the SAME fifth-last phase-twelve inlet. Width five is sufficient.
The actual crop15 and terminal20/exit21 ports are derived from h. -/
theorem returning_phase_eleven_nine_fifth_low_twelve_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hx : capCell k R 11 5=9)
    (ha : capCell k R 11 4=6) (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5)
    (he : fifthLastLowAtEleven k R=1) :
    fifthLastLowAtTwelve k R=0 := by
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
  have inlet11 : L 11 0=1 := he
  have result := nine_tail_low_twelve_zero A L H hA hL hlow hhigh hhighEnd
    hodd heven crop15 raw16 term20 exit19 exit21
    ⟨(hcap 0 (by decide)).trans hx,(hcap 1 (by decide)).trans ha,
      (hcap 2 (by decide)).trans hb,(hcap 3 (by decide)).trans hc,
      (hcap 4 (by decide)).trans hd⟩ inlet11
  exact result

private theorem q13_eight_residue (s : Nat) (hs : s≤1) :
    (8+s)%10=8+s := by
  omega

private theorem q13_seventh_fiber (p e f C s Z : Nat)
    (he : e≤1) (hf : f≤1)
    (hC : C=(p+e)%10+(p+1)%10)
    (hs : s=(C+f)/10)
    (hZ : Z=8+s+C%10) (hZ14 : Z≤14) :
    p≠13 ∧ p≠18 ∧ (p=14 → e=1) ∧ (p=17 → e=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hp
    have CC : C=7+e := by omega
    have ss : s=0 := by omega
    omega
  · intro hp
    have CC : C=17+e := by omega
    have ss : s=1 := by omega
    omega
  · intro hp
    by_cases ee : e=0
    · have CC : C=9 := by simpa only [hp,ee] using hC
      omega
    · omega
  · intro hp
    by_cases ee : e=0
    · exact ee
    · have e1 : e=1 := by omega
      have CC : C=16 := by simpa only [hp,e1] using hC
      have ss : s=1 := by omega
      omega

/-- New restrictions in the thirteen sixth-cell arm, on the SAME return.
The conclusion does not assert a two-value cover or realization of any
surviving seventh value. The accepted Seventh lower bound can be composed
externally; no Seventh runtime input is required by this source. -/
theorem returning_phase_nine_ten_thirteen_seventh_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw7 : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=13) :
    fifthLastLowAtTwelve k R=0 ∧
    (9≤capCell k R 11 6 ∧ capCell k R 11 6≤14) ∧
    capCell k R 9 7≠13 ∧ capCell k R 9 7≠18 ∧
    (capCell k R 9 7=14 → seventhLastLowAtNineQ13 k R=1) ∧
    (capCell k R 9 7=17 → seventhLastLowAtNineQ13 k R=0) := by
  have hw : 6≤(R 0).length := Nat.le_trans (by decide) hw7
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
    exact existingQ13ThirteenCarry (L 9 2) l92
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
  have hqA : A 9 0=13 := cq.trans hq
  have old := returning_phase_nine_upper_sixth_profile k R hk h hw ha hb hc hd
  have selected := old.1 hy
  have e1 : sixthLastLowAtNine k R=1 := by
    rcases selected.1 with s13 | s14 | s18
    · exact s13.2
    · exact False.elim ((by decide : (13:Nat)≠14) (hq.symm.trans s14.1))
    · exact False.elim ((by decide : (13:Nat)≠18) (hq.symm.trans s18))
  have t1 : fifthLastLowAtEleven k R=1 := selected.2 (Or.inl hq)
  have l90 : L 9 0=1 := ce.trans e1
  have l91 : L 9 1=1 := by
    simpa only [hqA,l90] using lo90
  have l92one : L 9 2=1 := by
    simpa only [hyA,l91] using lo91
  have q10 : A 10 0=8 := by
    simpa only [hqA,l90,hyA] using oddq
  have y10 : A 10 1=1 := by
    simpa only [hyA,l91] using oddy
  have l101zero : L 10 1=0 :=
    q13_small_carry (A 10 0) (L 10 0) (L 10 1)
      (by rw [q10]; decide) (hL 10 0) lo100
  have y11 : A 11 1=9 := by
    simpa only [y10,l101zero,q10] using evenp
  have a11 : A 11 2=6 := by
    simpa only [l92one,y10,l101zero] using rowa
  have b11 : A 11 3=6 := by
    simpa only [l92one] using row11.1
  have low12 : fifthLastLowAtTwelve k R=0 :=
    returning_phase_eleven_nine_fifth_low_twelve_zero k R hk h
      (Nat.le_trans (by decide : 5≤6) hw)
      ((hcap 11 1 (by decide)).symm.trans y11)
      (cap112.symm.trans a11) (cap113.symm.trans b11)
      (cap114.symm.trans row11.2.1) (cap115.symm.trans row11.2.2) t1
  have high116 : H 11 6=0 := hhighEnd 11
  have high115 : H 11 5=0 := by
    simpa only [row11.2.2,high116] using hhigh 11 5 (by decide)
  have high114 : H 11 4=0 := by
    simpa only [row11.2.1,high115] using hhigh 11 4 (by decide)
  have high113 : H 11 3=0 := by
    simpa only [b11,high114] using hhigh 11 3 (by decide)
  have high112 : H 11 2=0 := by
    simpa only [a11,high113] using hhigh 11 2 (by decide)
  have high111 : H 11 1=0 := by
    simpa only [y11,high112] using hhigh 11 1 (by decide)
  have odd110 : A 12 0=(A 11 0+L 11 0)%10+A 11 0%10 := by
    have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
    have parity : ¬11%2=0 := by decide
    have hh := right_cap_interior_step 11 (j+0) (Q 11) (Q 12)
      (hedge 11) (existingCarry06AnchorPositive 2 (R 0).length 0 (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 5 0 (by decide))
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 5 0 (by decide))
    have hh' : A 12 0=(A 11 0+L 11 0)%10+(A 11 0+H 11 1)%10 := by
      simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_false,Nat.add_assoc] using hh
    simpa only [high111,Nat.add_zero] using hh'
  have lo110 : L 11 1=(A 11 0+L 11 0)/10 := hlow 11 0 (by decide)
  have lo120 : L 12 1=(A 12 0+L 12 0)/10 := hlow 12 0 (by decide)
  have l111one : L 11 1=1 := ct.trans t1
  have l121zero : L 12 1=0 := by
    have hj : j+1=3+(R 0).length := Nat.add_right_comm 2 (R 0).length 1
    change lowAt (Q 12) (rightFrameAt 12).lowIn (j+1)=0
    simpa only [fifthLastLowAtTwelve,Q,hj] using low12
  have bound := existingQ13ZeroPrefixFiber
    (A 11 0) (L 11 0) (A 12 0) (L 12 0) 0
    (hA 11 0) (hL 11 0) (by decide)
    (lo110.symm.trans l111one)
    (by simpa only [Nat.add_zero] using odd110)
    (lo120.symm.trans l121zero)
  let p := cell (Q 9) (j-1)
  let e := lowAt (Q 9) (rightFrameAt 9).lowIn (j-1)
  let C := cell (Q 10) (j-1)
  let f := lowAt (Q 10) (rightFrameAt 10).lowIn (j-1)
  have he : e≤1 :=
    existingPhaseElevenLowBound (Q 9) (hedge 9).1 (rightFrameAt 9).lowIn
      (j-1) (low_in_le 9)
  have hf : f≤1 :=
    existingPhaseElevenLowBound (Q 10) (hedge 10).1 (rightFrameAt 10).lowIn
      (j-1) (low_in_le 10)
  have jpos : 0<j-1 := by dsimp [j]; omega
  have jsucc : j-1+1=j := by dsimp [j]; omega
  have jlt (u : Nat) : j-1<(Q u).length := by
    rw [hlen]
    dsimp [j]
    omega
  have high91one : H 9 1=1 := by
    simpa only [hyA] using reverse91
  have high90 : H 9 0=1 := by
    simpa only [hqA,high91one] using hhigh 9 0 (by decide)
  have high101zero : H 10 1=0 := by
    simpa only [y10] using reverse101
  have high100zero : H 10 0=0 := by
    simpa only [q10,high101zero] using hhigh 10 0 (by decide)
  have predecessorOdd : C=(p+e)%10+(p+1)%10 := by
    have crop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have parity : ¬9%2=0 := by decide
    have hh := right_cap_interior_step 9 (j-1) (Q 9) (Q 10)
      (hedge 9) jpos (jlt 9)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero] <;> exact jlt 10)
    have hr : highAt (Q 9) (rightFrameAt 9).highIn ((j-1)+1)=1 := by
      simpa only [H,jsucc,Nat.add_zero] using high90
    simpa only [C,p,e,cell,crop,Nat.sub_zero,parity,ite_false,hr] using hh
  have predecessorLow : L 10 0=(C+f)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn (j-1) (jlt 10)
    simpa only [L,C,f,cell,jsucc,Nat.add_zero] using hh
  have firstEven : A 11 0=(8+L 10 0)%10+C%10 := by
    have crop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have parity : 10%2=0 := by decide
    have hh := right_cap_interior_step 10 j (Q 10) (Q 11)
      (hedge 10) (by dsimp [j]; omega)
      (by rw [hlen]; omega)
      (by rw [crop] <;> exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen]; omega)
    have hh' : A 11 0=(A 10 0+L 10 0)%10+(C+H 10 0)%10 := by
      simpa only [A,L,H,C,cell,crop,Nat.sub_zero,parity,ite_true,Nat.add_zero] using hh
    simpa only [q10,high100zero,Nat.add_zero] using hh'
  have firstLinear : A 11 0=8+L 10 0+C%10 := by
    simpa only [q13_eight_residue (L 10 0) (hL 10 0)] using firstEven
  have pullback := q13_seventh_fiber p e f C (L 10 0) (A 11 0)
    he hf predecessorOdd predecessorLow firstLinear bound.2.1
  have capP : p=capCell k R 9 7 := by
    have hb0 : (word 9).length=8 := (existingPhaseElevenPorts 9).1
    have hj : j-1=(word 9).length+((R 0).length-7) := by
      dsimp [j]
      rw [hb0]
      omega
    change (word 9++periodicRow (304*k) R 9).getD (j-1) 0=
      (periodicRow (304*k) R 9).getD ((R 0).length-7) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word 9) (periodicRow (304*k) R 9)
      ((R 0).length-7)
  have inletP : e=seventhLastLowAtNineQ13 k R := by
    have hj : j-1=1+(R 0).length := by dsimp [j]; omega
    simp only [e,seventhLastLowAtNineQ13,Q,hj]
  have capSix : A 11 0=capCell k R 11 6 := hcap 11 0 (by decide)
  refine ⟨low12,?_,?_,?_,?_,?_⟩
  · simpa only [capSix] using And.intro bound.1 bound.2.1
  · simpa only [capP] using pullback.1
  · simpa only [capP] using pullback.2.1
  · simpa only [capP,inletP] using pullback.2.2.1
  · simpa only [capP,inletP] using pullback.2.2.2

end NeutralNineCap.EightBulkThirteenLateCarry

#print axioms NeutralNineCap.EightBulkThirteenLateCarry.returning_phase_eleven_nine_fifth_low_twelve_zero
#print axioms NeutralNineCap.EightBulkThirteenLateCarry.returning_phase_nine_ten_thirteen_seventh_restrictions
