import P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
import P196.NeutralNineCap.EightBulkThirteenLateCarry

/-! Exclude the remaining zero/zero C14 inlet branch on the SAME complete
positive304*k right-cap return. The broader phase11 tail [10,6,6,2,5]
is excluded first, using the accepted actual TailTrace and the original
phase20/21 boundary conditions. Source candidate; native verification pending.
-/
namespace NeutralNineCap.EightBulkFourteenZeroInlet

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkFourteenSeventhBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option profiler true

macro "existingC14TailTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.TailTrace))
macro "existingC14TailCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.tailCell))
macro "existingC14TailLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.tailLow))
macro "existingC14TailHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.tailHigh))
macro "existingC14ActualTail" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.actual_tail_trace))
macro "existingC14TailCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.tail_cap))
macro "existingC14EarlyTrace" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.EarlyTrace))
macro "existingC14EarlyCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.earlyCell))
macro "existingC14EarlyLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.earlyLow))
macro "existingC14EarlyHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.earlyHigh))
macro "existingC14ActualEarly" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.actual_early_trace))
macro "existingC14EarlyCap" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.early_cap))
macro "existingC14EarlyExact" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenSeventhBoundary
    `NeutralNineCap.EightBulkFourteenSeventhBoundary.fourteen_early_exact))

macro "existingC14Q13Shifted" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenLateCarry
    `NeutralNineCap.EightBulkThirteenLateCarry.q13_shifted_row17))
macro "existingC14Q13LastThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenLateCarry
    `NeutralNineCap.EightBulkThirteenLateCarry.q13_last_three_specialization))

private theorem small_carry (a e : Nat) (ha : a≤8) (he : e≤1) :
    (a+e)/10=0 := by omega

private theorem teen_carry (a e : Nat) (ha : 10≤a) (hb : a≤18) (he : e≤1) :
    (a+e)/10=1 := by omega

private theorem digit_ten (e : Nat) (he : e≤1) : (10+e)%10=e := by omega

private theorem early_first_image (e f : Nat) (he : e≤1) (hf : f≤1) :
    (4+e+f)%10+(4+e)%10=8+2*e+f := by omega

private theorem selected_crop_third
    (e f g s t x y b c a : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hs : s≤1) (ht : t≤1)
    (hx : x=(14+(8+2*e+f+g)/10)%10+(9+2*e+f)%10)
    (hy : y=(x+s)%10+(x+1)%10)
    (hb : b=(x+s)/10) (hb1 : b=1)
    (hc : c=(y+t)/10)
    (ha : a=(b+c)%10+y%10) : a=8 ∨ a=9 := by
  rcases existingCarry06BitCases e he with rfl | rfl
  · have hr : x=(14+(8+f+g)/10)%10+(8+f+1)%10 := by
      simpa only [Nat.mul_zero,Nat.add_zero,
        show 9+f=8+f+1 by omega] using hx
    have hc' : a=(b+(y+t)/10)%10+y%10 := by
      simpa only [hc] using ha
    have hz : (5:Nat)=3+(b+1)%10 := by
      simpa only [hb1] using (show (5:Nat)=3+(1+1)%10 by decide)
    have prior := existingC14Q13Shifted f g s t x b y a 5
      hf hg hs ht hr hb hy hc' hz
    rcases prior with h4 | h5
    · omega
    · exact h5.2
  · have hdiv : (8+2*1+f+g)/10=1 := by omega
    have hmod : (9+2*1+f)%10=1+f := by omega
    have xeq : x=6+f := by
      simp only [hdiv,hmod,Nat.reduceAdd,Nat.reduceMod] at hx
      omega
    omega

private theorem ten_tail_seventeen
    (A L H : Nat → Nat → Nat) (tr : existingC14TailTrace A L H)
    (start : A 11 0=10 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5) :
    (A 17 2=8 ∨ A 17 2=9) ∧ A 17 3=5 ∧ A 17 4=5 := by
  rcases start with ⟨a110,a111,a112,a113,a114⟩
  have h11 : H 11 5=0 := tr.high_end 11
  have h12 : H 12 5=1 := tr.high_end 12
  have h13 : H 13 5=0 := tr.high_end 13
  have h14 : H 14 5=0 := tr.high_end 14
  have h15 : H 15 5=0 := tr.high_end 15
  have h16 : H 16 5=1 := tr.high_end 16
  have hi114 : H 11 4=0 := by simpa only [a114,h11] using tr.high 11 4 (by decide)
  have hi113 : H 11 3=0 := by simpa only [a113,hi114] using tr.high 11 3 (by decide)
  have hi112 : H 11 2=0 := by simpa only [a112,hi113] using tr.high 11 2 (by decide)
  have hi111 : H 11 1=0 := by simpa only [a111,hi112] using tr.high 11 1 (by decide)
  have lo111 : L 11 1=1 := by
    simpa only [a110,teen_carry 10 (L 11 0) (by decide) (by decide) (tr.low_bound 11 0)]
      using tr.low 11 0 (by decide)
  have lo112 : L 11 2=0 := by simpa only [a111,lo111] using tr.low 11 1 (by decide)
  have lo113 : L 11 3=0 := by simpa only [a112,lo112] using tr.low 11 2 (by decide)
  have lo114 : L 11 4=0 := by simpa only [a113,lo113] using tr.low 11 3 (by decide)
  have a120 : A 12 0=L 11 0 := by
    simpa only [a110,hi111,Nat.add_zero,digit_ten (L 11 0) (tr.low_bound 11 0)]
      using tr.odd 11 (Or.inl rfl) 0 (by decide)
  have a121 : A 12 1=13 := by simpa only [a111,lo111,hi112] using tr.odd 11 (Or.inl rfl) 1 (by decide)
  have a122 : A 12 2=12 := by simpa only [a112,lo112,hi113] using tr.odd 11 (Or.inl rfl) 2 (by decide)
  have a123 : A 12 3=4 := by simpa only [a113,lo113,hi114] using tr.odd 11 (Or.inl rfl) 3 (by decide)
  have a124 : A 12 4=10 := by simpa only [a114,lo114,h11] using tr.odd 11 (Or.inl rfl) 4 (by decide)
  have lo121 : L 12 1=0 := by
    simpa only [a120,small_carry (L 11 0) (L 12 0)
      (Nat.le_trans (tr.low_bound 11 0) (by decide : 1≤8)) (tr.low_bound 12 0)]
      using tr.low 12 0 (by decide)
  have lo122 : L 12 2=1 := by simpa only [a121,lo121] using tr.low 12 1 (by decide)
  have lo123 : L 12 3=1 := by simpa only [a122,lo122] using tr.low 12 2 (by decide)
  have lo124 : L 12 4=0 := by simpa only [a123,lo123] using tr.low 12 3 (by decide)
  have hi124 : H 12 4=1 := by simpa only [a124,h12] using tr.high 12 4 (by decide)
  have hi123 : H 12 3=0 := by simpa only [a123,hi124] using tr.high 12 3 (by decide)
  have hi122 : H 12 2=1 := by simpa only [a122,hi123] using tr.high 12 2 (by decide)
  have hi121 : H 12 1=1 := by simpa only [a121,hi122] using tr.high 12 1 (by decide)
  have a131 : A 13 1=4+L 11 0 := by
    have hh := tr.even 12 (Or.inl rfl) 1 (by decide) (by decide)
    simp only [a121,lo121,a120,hi121,Nat.reduceAdd,Nat.reduceSub] at hh
    have hb := tr.low_bound 11 0
    omega
  have a132 : A 13 2=7 := by simpa only [a122,lo122,a121,hi122] using tr.even 12 (Or.inl rfl) 2 (by decide) (by decide)
  have a133 : A 13 3=7 := by simpa only [a123,lo123,a122,hi123] using tr.even 12 (Or.inl rfl) 3 (by decide) (by decide)
  have a134 : A 13 4=5 := by simpa only [a124,lo124,a123,hi124] using tr.even 12 (Or.inl rfl) 4 (by decide) (by decide)
  have lo132 : L 13 2=0 := by
    have hb := tr.low_bound 11 0
    simpa only [a131,small_carry (4+L 11 0) (L 13 1) (by omega) (tr.low_bound 13 1)]
      using tr.low 13 1 (by decide)
  have lo133 : L 13 3=0 := by simpa only [a132,lo132] using tr.low 13 2 (by decide)
  have lo134 : L 13 4=0 := by simpa only [a133,lo133] using tr.low 13 3 (by decide)
  have hi134 : H 13 4=0 := by simpa only [a134,h13] using tr.high 13 4 (by decide)
  have hi133 : H 13 3=0 := by simpa only [a133,hi134] using tr.high 13 3 (by decide)
  have hi132 : H 13 2=0 := by simpa only [a132,hi133] using tr.high 13 2 (by decide)
  have a141 : A 14 1=8+2*L 11 0+L 13 1 := by
    simpa only [a131,hi132,Nat.add_zero,
      early_first_image (L 11 0) (L 13 1) (tr.low_bound 11 0) (tr.low_bound 13 1)]
      using tr.odd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
  have a142 : A 14 2=14 := by simpa only [a132,lo132,hi133] using tr.odd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have a143 : A 14 3=14 := by simpa only [a133,lo133,hi134] using tr.odd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
  have a144 : A 14 4=10 := by simpa only [a134,lo134,h13] using tr.odd 13 (Or.inr (Or.inl rfl)) 4 (by decide)
  have lo142 : L 14 2=(8+2*L 11 0+L 13 1+L 14 1)/10 := by
    simpa only [a141] using tr.low 14 1 (by decide)
  have lo143 : L 14 3=1 := by
    simpa only [a142,teen_carry 14 (L 14 2) (by decide) (by decide) (tr.low_bound 14 2)] using tr.low 14 2 (by decide)
  have lo144 : L 14 4=1 := by simpa only [a143,lo143] using tr.low 14 3 (by decide)
  have hi144 : H 14 4=1 := by simpa only [a144,h14] using tr.high 14 4 (by decide)
  have hi143 : H 14 3=1 := by simpa only [a143,hi144] using tr.high 14 3 (by decide)
  have hi142 : H 14 2=1 := by simpa only [a142,hi143] using tr.high 14 2 (by decide)
  have a152 : A 15 2=(14+(8+2*L 11 0+L 13 1+L 14 1)/10)%10+
      (9+2*L 11 0+L 13 1)%10 := by
    have hh := tr.even 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
    simpa only [a142,lo142,a141,hi142,
      show 8+2*L 11 0+L 13 1+1=9+2*L 11 0+L 13 1 by omega] using hh
  have a153 : A 15 3=10 := by simpa only [a143,lo143,a142,hi143] using tr.even 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
  have a154 : A 15 4=6 := by simpa only [a144,lo144,a143,hi144] using tr.even 14 (Or.inr (Or.inl rfl)) 4 (by decide) (by decide)
  have lo153 : L 15 3=(A 15 2+L 15 2)/10 := tr.low 15 2 (by decide)
  have lo154 : L 15 4=1 := by
    simpa only [a153,teen_carry 10 (L 15 3) (by decide) (by decide) (tr.low_bound 15 3)] using tr.low 15 3 (by decide)
  have lo155 : L 15 5=0 := by simpa only [a154,lo154] using tr.low 15 4 (by decide)
  have hi154 : H 15 4=0 := by simpa only [a154,h15] using tr.high 15 4 (by decide)
  have hi153 : H 15 3=1 := by simpa only [a153,hi154] using tr.high 15 3 (by decide)
  have a161 : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+1)%10 := by
    simpa only [hi153] using tr.crop15 1 (by decide)
  have a162 : A 16 2=L 15 3 := by
    simpa only [a153,hi154,Nat.add_zero,digit_ten (L 15 3) (tr.low_bound 15 3)] using tr.crop15 2 (by decide)
  have a163 : A 16 3=13 := by simpa only [a154,lo154,h15] using tr.crop15 3 (by decide)
  have a164 : A 16 4=10 := by simpa only [lo155] using tr.raw16
  have bit162 : A 16 2≤1 := by simpa only [a162] using tr.low_bound 15 3
  have lo162 : L 16 2=(A 16 1+L 16 1)/10 := tr.low 16 1 (by decide)
  have lo163 : L 16 3=0 := by
    simpa only [small_carry (A 16 2) (L 16 2)
      (Nat.le_trans bit162 (by decide : 1≤8)) (tr.low_bound 16 2)] using tr.low 16 2 (by decide)
  have lo164 : L 16 4=1 := by simpa only [a163,lo163] using tr.low 16 3 (by decide)
  have hi164 : H 16 4=1 := by simpa only [a164,h16] using tr.high 16 4 (by decide)
  have hi163 : H 16 3=1 := by simpa only [a163,hi164] using tr.high 16 3 (by decide)
  have hi162 : H 16 2=0 := by
    simpa only [hi163,small_carry (A 16 2) 1
      (Nat.le_trans bit162 (by decide : 1≤8)) (by decide)] using tr.high 16 2 (by decide)
  have a172 : A 17 2=(A 16 2+L 16 2)%10+A 16 1%10 := by
    simpa only [hi162,Nat.add_zero] using tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide) (by decide)
  have a173 : A 17 3=4+A 16 2 := by
    have hh := tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide)
    simp only [a163,lo163,hi163,Nat.reduceAdd,Nat.reduceSub] at hh
    omega
  have a174 : A 17 4=5 := by
    simpa only [a164,lo164,a163,hi164] using tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide) (by decide)
  have low174 : L 17 4=0 := by
    have hp : A 17 3≤8 := by omega
    simpa only [small_carry (A 17 3) (L 17 3) hp (tr.low_bound 17 3)] using tr.low 17 3 (by decide)
  have lowShift (u i : Nat) (hi : i≤3) :
      L u ((i+1)+1)=(A u (i+1)+L u (i+1))/10 := tr.low u (i+1) (Nat.succ_le_succ hi)
  have highShift (u i : Nat) (hi : i≤3) :
      H u (i+1)=(A u (i+1)+H u ((i+1)+1))/10 := tr.high u (i+1) (Nat.succ_le_succ hi)
  have later := existingFourteenSeventeenFiber
    (fun u i => A u (i+1)) (fun u i => L u (i+1)) (fun u i => H u (i+1))
    (fun u i => tr.coeff_bound u (i+1)) (fun u i => tr.low_bound u (i+1)) lowShift highShift
    (show H 17 5=0 from tr.high_end 17) (show H 18 5=0 from tr.high_end 18)
    (show H 19 5=0 from tr.high_end 19)
    (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide))
    (tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide))
    (tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide))
    tr.term20 tr.exit19 (Or.inr ⟨a174,low174⟩)
  have allowed : A 17 3=0 ∨ A 17 3=2 ∨ A 17 3=5 ∨ A 17 3=7 := later.2 a174
  have bitOne : A 16 2=1 := by rcases allowed with h0 | h2 | h5 | h7 <;> omega
  have selected := selected_crop_third
    (L 11 0) (L 13 1) (L 14 1) (L 15 2) (L 16 1)
    (A 15 2) (A 16 1) (A 16 2) (L 16 2) (A 17 2)
    (tr.low_bound 11 0) (tr.low_bound 13 1) (tr.low_bound 14 1)
    (tr.low_bound 15 2) (tr.low_bound 16 1) a152 a161
    (a162.trans lo153) bitOne lo162 a172
  exact ⟨selected,by omega,a174⟩

private theorem last_three_eight_nine_impossible
    (A L H : Nat → Nat → Nat) (tr : existingC14TailTrace A L H)
    (start : (A 17 2=8 ∨ A 17 2=9) ∧ A 17 3=5 ∧ A 17 4=5) : False := by
  exact existingC14Q13LastThree A L H tr.coeff_bound tr.low_bound tr.low tr.high
    (show H 17 5=0 from tr.high_end 17)
    (show H 18 5=0 from tr.high_end 18)
    (show H 19 5=0 from tr.high_end 19)
    (show H 20 5=1 from tr.high_end 20)
    (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide))
    (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
    (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide))
    (tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3 (by decide) (by decide))
    (tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide))
    (tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 3 (by decide))
    (tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide))
    (tr.even 20 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 4 (by decide) (by decide))
    tr.term20 tr.exit19 tr.exit21 start

/-- No entering carry is assumed: the original phase11 last-five tail
[10,6,6,2,5] is excluded on the SAME positive304*k return. -/
theorem returning_phase_eleven_ten_six_tail_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hy : capCell k R 11 5=10)
    (ha : capCell k R 11 4=6) (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) : False := by
  let A := existingC14TailCell k R
  let L := existingC14TailLow k R
  let H := existingC14TailHigh k R
  have tr : existingC14TailTrace A L H := existingC14ActualTail k R hk h hw
  have start : A 11 0=10 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5 :=
    ⟨(existingC14TailCap k R hw 11 0 (by decide)).trans hy,
     (existingC14TailCap k R hw 11 1 (by decide)).trans ha,
     (existingC14TailCap k R hw 11 2 (by decide)).trans hb,
     (existingC14TailCap k R hw 11 3 (by decide)).trans hc,
     (existingC14TailCap k R hw 11 4 (by decide)).trans hd⟩
  exact last_three_eight_nine_impossible A L H tr (ten_tail_seventeen A L H tr start)

private theorem fourteen_zero_eleven_tail
    (A L H : Nat → Nat → Nat) (tr : existingC14EarlyTrace A L H)
    (start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=0) (hf : L 10 1=0) :
    A 11 2=10 ∧ A 11 3=6 ∧ A 11 4=6 ∧ A 11 5=2 ∧ A 11 6=5 := by
  have early := existingC14EarlyExact A L H tr start he
  rcases early with ⟨⟨a101,a102,a103,a104,a105,a106⟩,
    ⟨hi101,hi102,hi103,hi104,hi105,hi106⟩,hi91⟩
  have lo102 : L 10 2=0 := by simpa only [a101,hf] using tr.low 10 1 (by decide)
  have lo103 : L 10 3=0 := by simpa only [a102,lo102] using tr.low 10 2 (by decide)
  have lo104 : L 10 4=1 := by simpa only [a103,lo103] using tr.low 10 3 (by decide)
  have lo105 : L 10 5=0 := by simpa only [a104,lo104] using tr.low 10 4 (by decide)
  have lo106 : L 10 6=0 := by simpa only [a105,lo105] using tr.low 10 5 (by decide)
  have a112 : A 11 2=10 := by simpa only [a102,lo102,a101,hi102] using tr.even10 2 (by decide) (by decide)
  have a113 : A 11 3=6 := by simpa only [a103,lo103,a102,hi103] using tr.even10 3 (by decide) (by decide)
  have a114 : A 11 4=6 := by simpa only [a104,lo104,a103,hi104] using tr.even10 4 (by decide) (by decide)
  have a115 : A 11 5=2 := by simpa only [a105,lo105,a104,hi105] using tr.even10 5 (by decide) (by decide)
  have a116 : A 11 6=5 := by simpa only [a106,lo106,a105,hi106] using tr.even10 6 (by decide) (by decide)
  exact ⟨a112,a113,a114,a115,a116⟩

private theorem actual_fourteen_zero_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=14)
    (he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=0) : False := by
  let A := existingC14EarlyCell k R
  let L := existingC14EarlyLow k R
  let H := existingC14EarlyHigh k R
  have tr : existingC14EarlyTrace A L H := existingC14ActualEarly k R hk h
  have index1 : 1+(R 0).length+1=2+(R 0).length := Nat.add_right_comm 1 (R 0).length 1
  have start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧ A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6 :=
    ⟨(existingC14EarlyCap k R hw 9 1 (by decide)).trans hq,
     (existingC14EarlyCap k R hw 9 2 (by decide)).trans hy,
     (existingC14EarlyCap k R hw 9 3 (by decide)).trans ha,
     (existingC14EarlyCap k R hw 9 4 (by decide)).trans hb,
     (existingC14EarlyCap k R hw 9 5 (by decide)).trans hc,
     (existingC14EarlyCap k R hw 9 6 (by decide)).trans hd⟩
  have e0 : L 9 1=0 := by
    change lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length+1)=0
    simpa only [index1,sixthLastLowAtNine] using he
  have f0 : L 10 1=0 := by
    change lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (1+(R 0).length+1)=0
    simpa only [index1,sixthLastLowAtTen] using hf
  have tail := fourteen_zero_eleven_tail A L H tr start e0 f0
  exact returning_phase_eleven_ten_six_tail_impossible k R hk h
    (Nat.le_trans (by decide : 5≤7) hw)
    ((existingC14EarlyCap k R hw 11 2 (by decide)).symm.trans tail.1)
    ((existingC14EarlyCap k R hw 11 3 (by decide)).symm.trans tail.2.1)
    ((existingC14EarlyCap k R hw 11 4 (by decide)).symm.trans tail.2.2.1)
    ((existingC14EarlyCap k R hw 11 5 (by decide)).symm.trans tail.2.2.2.1)
    ((existingC14EarlyCap k R hw 11 6 (by decide)).symm.trans tail.2.2.2.2)

/-- The entire phase9 sixth14 branch with fifth10 is excluded. Both actual
sixth carries are derived or split internally; no carry premise is added. -/
theorem returning_phase_nine_fourteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=14) : False := by
  have profile := returning_phase_nine_upper_sixth_profile k R hk h
    (Nat.le_trans (by decide : 6≤7) hw) ha hb hc hd
  have alternatives := (profile.1 hy).1
  have he : sixthLastLowAtNine k R=0 := by
    rcases alternatives with h13 | h14 | h18 <;> omega
  have bound : sixthLastLowAtTen k R≤1 :=
    existingPhaseElevenLowBound (fullRow k R 10) (existingPhaseElevenEdge k R hk h 10).1
      (rightFrameAt 10).lowIn (2+(R 0).length) (low_in_le 10)
  rcases existingCarry06BitCases (sixthLastLowAtTen k R) bound with hf | hf
  · exact actual_fourteen_zero_pair_impossible k R hk h hw ha hb hc hd hy hq he hf
  · exact returning_phase_nine_fourteen_inlet_pair_impossible k R hk h hw ha hb hc hd hy hq he hf

#print axioms returning_phase_eleven_ten_six_tail_impossible
#print axioms returning_phase_nine_fourteen_impossible
end NeutralNineCap.EightBulkFourteenZeroInlet
