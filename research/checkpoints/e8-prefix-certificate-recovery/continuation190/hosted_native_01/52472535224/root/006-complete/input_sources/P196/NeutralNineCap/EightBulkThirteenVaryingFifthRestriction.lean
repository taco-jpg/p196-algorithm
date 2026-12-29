import P196.NeutralNineCap.EightBulkElevenNineVaryingFifthTransport
import P196.NeutralNineCap.EightBulkSeventeenSmallThirdProfile

/-! New exclusions in the varying-fifth branch, retaining the original return.
The full crop15 relation keeps every entering carry. No pending Late26
module is required. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenVaryingFifthRestriction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkThirteenLateCarry
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkElevenNineVaryingFifthTransport
open NeutralNineCap.EightBulkSeventeenSmallThirdProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000
set_option profiler true
set_option trace.profiler.threshold 1

private theorem repair_bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem repair_zero_three (b x : Nat) (hb : b≤1)
    (eqn : x=(3+b)/10) : x=0 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_odd_three (b x : Nat) (hb : b≤1)
    (eqn : x=(3+b)%10+3) : x=6+b := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_high_six (b x : Nat) (hb : b≤1)
    (eqn : x=(6+b+1)/10) : x=0 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_low_six (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=(6+b+c)/10) : x=0 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_even_six (b c u x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=(6+b+c)%10+u%10) : x=6+b+c+u%10 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_fourteen_six (b x : Nat) (hb : b≤1)
    (eqn : x=4+(6+b+1)%10) : x=11+b := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_high_eleven (b x : Nat) (hb : b≤1)
    (eqn : x=(11+b+1)/10) : x=1 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_low_eleven (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=(11+b+c)/10) : x=1 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_crop_eleven (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=(11+b+c)%10+(11+b+1)%10) : x=3+2*b+c := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_high_three (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=(3+2*b+c)/10) : x=0 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_low_three (b c n x : Nat)
    (hb : b≤1) (hc : c≤1) (hn : n≤1)
    (eqn : x=(3+2*b+c+n)/10) : x=0 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    rcases repair_bit_cases n hn with rfl | rfl <;>
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_even_three (b c n u x : Nat)
    (hb : b≤1) (hc : c≤1) (hn : n≤1)
    (eqn : x=(3+2*b+c+n)%10+u%10) : x=3+2*b+c+n+u%10 := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    rcases repair_bit_cases n hn with rfl | rfl <;>
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_one_three (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (eqn : x=1+(3+2*b+c)%10) : x=4+2*b+c := by
  rcases repair_bit_cases b hb with rfl | rfl <;>
    rcases repair_bit_cases c hc with rfl | rfl <;>
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using eqn

private theorem repair_small_third (s v a : Nat) (hs : s≤1) (hv : v≤1)
    (eqn : a=4+2*s+v) : a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega

private theorem repair_fifteen_low (w v : Nat) (hw : w≤1)
    (eqn : v=(15+w)/10) : v=1 := by
  rcases repair_bit_cases w hw with rfl | rfl <;>
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using eqn

private theorem repair_five_profile_impossible (a r : Nat) (ha : a=5)
    (profile : (a=4 ∧ r=1) ∨ (a=6 ∧ r=1) ∨ (a=7 ∧ r=0)) : False := by
  omega

private theorem repair_necessary (y p : Nat) (hp : p≤1)
    (bad : ¬(y=9 ∨ y=17 ∨ (y=12 ∧ p=1) ∨
      (y=13 ∧ p=0) ∨ (y=14 ∧ p=1))) :
    y≠9 ∧ y≠17 ∧ (y=12 → p=0) ∧ (y=13 → p=1) ∧ (y=14 → p=0) := by
  omega

private theorem trace_varying_fifth_crop
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a2 : A 13 2=3) (a3 : A 13 3=7) (a4 : A 13 4=7) (a5 : A 13 5=5) :
    A 14 1=(A 13 1+L 13 1)%10+A 13 1%10 ∧
    L 13 2=(A 13 1+L 13 1)/10 ∧
    L 14 2=(A 14 1+L 14 1)/10 ∧
    A 15 2=6+L 13 2+L 14 2+A 14 1%10 ∧
    L 15 3=(A 15 2+L 15 2)/10 ∧
    A 16 1=(A 15 2+L 15 2)%10+(A 15 2+1)%10 ∧
    L 16 2=(A 16 1+L 16 1)/10 ∧
    A 17 2=3+2*L 13 2+L 15 3+L 16 2+A 16 1%10 ∧
    A 17 3=4+2*L 13 2+L 15 3 ∧ A 17 4=5 ∧ A 17 5=5 := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by simpa [a5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by simpa [a4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by simpa [a3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by simpa [a2,h133] using tr.high 13 2 (by decide)
  have l132 : L 13 2=(A 13 1+L 13 1)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 13 1 (by decide)
  have l133 : L 13 3=0 := by
    have eqn := tr.low 13 2 (by decide)
    have bit := tr.low_bound 13 2
    simp only [a2,Nat.reduceAdd] at eqn
    exact repair_zero_three (L 13 2) (L 13 3) bit eqn
  have l134 : L 13 4=0 := by simpa [a3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by simpa [a4,l134] using tr.low 13 4 (by decide)
  have b1 : A 14 1=(A 13 1+L 13 1)%10+A 13 1%10 := by
    simpa only [h132,Nat.reduceAdd,Nat.add_zero] using tr.odd 13 (by decide) 1 (by decide)
  have b2 : A 14 2=6+L 13 2 := by
    have eqn := tr.odd 13 (by decide) 2 (by decide)
    have bit := tr.low_bound 13 2
    simp only [a2,h133,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] at eqn
    exact repair_odd_three (L 13 2) (A 14 2) bit eqn
  have b3 : A 14 3=14 := by simpa [a3,l133,h134] using tr.odd 13 (by decide) 3 (by decide)
  have b4 : A 14 4=14 := by simpa [a4,l134,h135] using tr.odd 13 (by decide) 4 (by decide)
  have b5 : A 14 5=10 := by simpa [a5,l135,h136] using tr.odd 13 (by decide) 5 (by decide)
  have h146 : H 14 6=0 := tr.high_end 14
  have h145 : H 14 5=1 := by simpa [b5,h146] using tr.high 14 5 (by decide)
  have h144 : H 14 4=1 := by simpa [b4,h145] using tr.high 14 4 (by decide)
  have h143 : H 14 3=1 := by simpa [b3,h144] using tr.high 14 3 (by decide)
  have h142 : H 14 2=0 := by
    have eqn := tr.high 14 2 (by decide)
    have bit := tr.low_bound 13 2
    simp only [b2,h143,Nat.reduceAdd] at eqn
    exact repair_high_six (L 13 2) (H 14 2) bit eqn
  have l142 : L 14 2=(A 14 1+L 14 1)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 14 1 (by decide)
  have l143 : L 14 3=0 := by
    have eqn := tr.low 14 2 (by decide)
    have bit13 := tr.low_bound 13 2
    have bit14 := tr.low_bound 14 2
    simp only [b2,Nat.reduceAdd] at eqn
    exact repair_low_six (L 13 2) (L 14 2) (L 14 3) bit13 bit14 eqn
  have l144 : L 14 4=1 := by simpa [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by simpa [b4,l144] using tr.low 14 4 (by decide)
  have c2 : A 15 2=6+L 13 2+L 14 2+A 14 1%10 := by
    have eqn := tr.even 14 (by decide) 2 (by decide) (by decide)
    have bit13 := tr.low_bound 13 2
    have bit14 := tr.low_bound 14 2
    simp only [b2,h142,Nat.reduceAdd,Nat.reduceSub,Nat.add_zero] at eqn
    exact repair_even_six (L 13 2) (L 14 2) (A 14 1) (A 15 2) bit13 bit14 eqn
  have c3 : A 15 3=11+L 13 2 := by
    have eqn := tr.even 14 (by decide) 3 (by decide) (by decide)
    have bit := tr.low_bound 13 2
    simp only [b3,l143,b2,h143,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMod] at eqn
    exact repair_fourteen_six (L 13 2) (A 15 3) bit eqn
  have c4 : A 15 4=10 := by simpa [b4,l144,b3,h144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have c5 : A 15 5=6 := by simpa [b5,l145,b4,h145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  have h156 : H 15 6=0 := tr.high_end 15
  have h155 : H 15 5=0 := by simpa [c5,h156] using tr.high 15 5 (by decide)
  have h154 : H 15 4=1 := by simpa [c4,h155] using tr.high 15 4 (by decide)
  have h153 : H 15 3=1 := by
    have eqn := tr.high 15 3 (by decide)
    have bit := tr.low_bound 13 2
    simp only [c3,h154,Nat.reduceAdd] at eqn
    exact repair_high_eleven (L 13 2) (H 15 3) bit eqn
  have l153 : L 15 3=(A 15 2+L 15 2)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 15 2 (by decide)
  have l154 : L 15 4=1 := by
    have eqn := tr.low 15 3 (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    simp only [c3,Nat.reduceAdd] at eqn
    exact repair_low_eleven (L 13 2) (L 15 3) (L 15 4) bit13 bit15 eqn
  have l155 : L 15 5=1 := by simpa [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by simpa [c5,l155] using tr.low 15 5 (by decide)
  have d1 : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+1)%10 := by
    simpa only [h153,Nat.reduceAdd] using tr.crop15 1 (by decide)
  have d2 : A 16 2=3+2*L 13 2+L 15 3 := by
    have eqn := tr.crop15 2 (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    simp only [c3,h154,Nat.reduceAdd] at eqn
    exact repair_crop_eleven (L 13 2) (L 15 3) (A 16 2) bit13 bit15 eqn
  have d3 : A 16 3=1 := by simpa [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by simpa [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by simpa [l156] using tr.pad15
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by simpa [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by simpa [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by simpa [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by
    have eqn := tr.high 16 2 (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    simp only [d2,h163,Nat.reduceAdd,Nat.add_zero] at eqn
    exact repair_high_three (L 13 2) (L 15 3) (H 16 2) bit13 bit15 eqn
  have l162 : L 16 2=(A 16 1+L 16 1)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 16 1 (by decide)
  have l163 : L 16 3=0 := by
    have eqn := tr.low 16 2 (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    have bit16 := tr.low_bound 16 2
    simp only [d2,Nat.reduceAdd] at eqn
    exact repair_low_three (L 13 2) (L 15 3) (L 16 2) (L 16 3) bit13 bit15 bit16 eqn
  have l164 : L 16 4=0 := by simpa [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by simpa [d4,l164] using tr.low 16 4 (by decide)
  have e2 : A 17 2=3+2*L 13 2+L 15 3+L 16 2+A 16 1%10 := by
    have eqn := tr.even 16 (by decide) 2 (by decide) (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    have bit16 := tr.low_bound 16 2
    simp only [d2,h162,Nat.reduceAdd,Nat.reduceSub,Nat.add_zero] at eqn
    exact repair_even_three (L 13 2) (L 15 3) (L 16 2) (A 16 1) (A 17 2)
      bit13 bit15 bit16 eqn
  have e3 : A 17 3=4+2*L 13 2+L 15 3 := by
    have eqn := tr.even 16 (by decide) 3 (by decide) (by decide)
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    simp only [d3,l163,d2,h163,Nat.reduceAdd,Nat.reduceSub,Nat.add_zero,Nat.reduceMod] at eqn
    exact repair_one_three (L 13 2) (L 15 3) (A 17 3) bit13 bit15 eqn
  have e4 : A 17 4=5 := by simpa [d4,l164,d3,h164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by simpa [d5,l165,d4,h165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  exact ⟨b1,l132,l142,c2,l153,d1,l162,e2,e3,e4,e5⟩

private theorem forbidden_early_values (y p t s U q C : Nat)
    (hp : p≤1) (ht : t≤1)
    (hs : s=(y+p)/10) (hU : U=(y+p)%10+y%10)
    (hq : q=(U+t)/10) (hC : C=6+s+q+U%10)
    (bad : y=9 ∨ y=17 ∨ (y=12 ∧ p=1) ∨
      (y=13 ∧ p=0) ∨ (y=14 ∧ p=1)) :
    (s=0 ∧ C=15) ∨
    (s=1 ∧ (C=12 ∨ C=13 ∨ C=16 ∨ C=17)) := by
  have bits (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
  rcases bad with rfl | rfl | ⟨rfl,hp1⟩ | ⟨rfl,hp0⟩ | ⟨rfl,hp1⟩ <;>
    rcases bits p hp with rfl | rfl <;>
    rcases bits t ht with rfl | rfl <;> simp_all

private theorem large_crop_fourth_impossible (C w n g v D b a r : Nat)
    (hc : C=12 ∨ C=13 ∨ C=16 ∨ C=17)
    (hw : w≤1) (hn : n≤1) (hg : g≤1)
    (hv : v=(C+w)/10) (hD : D=(C+w)%10+(C+1)%10)
    (hb : b=5+v+(D+n)/10+D%10) (ha : a=6+v)
    (hr : r=(b+g)/10)
    (profile : (a=4 ∧ r=1) ∨ (a=6 ∧ r=1) ∨ (a=7 ∧ r=0)) : False := by
  rcases hc with rfl | rfl | rfl | rfl <;>
    rcases repair_bit_cases w hw with rfl | rfl <;>
    rcases repair_bit_cases n hn with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hv hD <;>
    subst v <;> subst D <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hb ha <;>
    rcases profile with h4 | h6 | h7 <;> omega

private theorem forbidden_fifth_arithmetic (y p t w n g s U q C v D b a r : Nat)
    (hp : p≤1) (ht : t≤1) (hw : w≤1) (hn : n≤1) (hg : g≤1)
    (hs : s=(y+p)/10) (hU : U=(y+p)%10+y%10)
    (hq : q=(U+t)/10) (hC : C=6+s+q+U%10)
    (hv : v=(C+w)/10) (hD : D=(C+w)%10+(C+1)%10)
    (hb : b=3+2*s+v+(D+n)/10+D%10) (ha : a=4+2*s+v)
    (hr : r=(b+g)/10)
    (profile : (a=4 ∧ r=1) ∨ (a=6 ∧ r=1) ∨ (a=7 ∧ r=0))
    (bad : y=9 ∨ y=17 ∨ (y=12 ∧ p=1) ∨
      (y=13 ∧ p=0) ∨ (y=14 ∧ p=1)) : False := by
  rcases forbidden_early_values y p t s U q C hp ht hs hU hq hC bad with low | high
  · have hv15 : v=(15+w)/10 := by simpa only [low.2] using hv
    have v1 : v=1 := repair_fifteen_low w v hw hv15
    have a5 : a=5 := by
      simpa only [low.1,v1,Nat.reduceMul,Nat.reduceAdd] using ha
    exact repair_five_profile_impossible a r a5 profile
  · exact large_crop_fourth_impossible C w n g v D b a r
      high.2 hw hn hg hv hD
      (by simpa only [high.1] using hb)
      (by simpa only [high.1] using ha) hr profile

/-- Actual last4 [3,7,7,5] excludes fifth9/17 and fixes three incoming corners. -/
theorem returning_phase_thirteen_varying_fifth_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5≠9 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5≠17 ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=12 →
      tailLow k R 13 1=0) ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=13 →
      tailLow k R 13 1=1) ∧
    (NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=14 →
      tailLow k R 13 1=0) := by
  have tr := actual_tail_trace k R hk h hw
  have cap (u i : Nat) (hi : i≤5) := actual_tail_cap k R hw u i hi
  rcases trace_varying_fifth_crop (tailCell k R) (tailLow k R) (tailHigh k R) tr
    ((cap 13 2 (by decide)).trans a2) ((cap 13 3 (by decide)).trans a3)
    ((cap 13 4 (by decide)).trans a4) ((cap 13 5 (by decide)).trans a5) with
    ⟨Ueq,seq,qeq,Ceq,veq,Deq,low16,beq,third,last2,last1⟩
  have small : tailCell k R 17 3=4 ∨ tailCell k R 17 3=5 ∨
      tailCell k R 17 3=6 ∨ tailCell k R 17 3=7 := by
    have bit13 := tr.low_bound 13 2
    have bit15 := tr.low_bound 15 3
    exact repair_small_third (tailLow k R 13 2) (tailLow k R 15 3)
      (tailCell k R 17 3) bit13 bit15 third
  have smallCap : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=4 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=5 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=6 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 17 3=7 := by
    simpa only [cap 17 3 (by decide)] using small
  have actualProfile := returning_phase_seventeen_small_third_profile k R hk h hw
    smallCap ((cap 17 4 (by decide)).symm.trans last2)
    ((cap 17 5 (by decide)).symm.trans last1)
  have coarse : (tailCell k R 17 3=4 ∧ tailLow k R 17 3=1) ∨
      (tailCell k R 17 3=6 ∧ tailLow k R 17 3=1) ∨
      (tailCell k R 17 3=7 ∧ tailLow k R 17 3=0) := by
    rcases actualProfile with h4 | h6 | h7
    · exact Or.inl ⟨(cap 17 3 (by decide)).trans h4.1,h4.2.1⟩
    · exact Or.inr (Or.inl ⟨(cap 17 3 (by decide)).trans h6.1,h6.2.1⟩)
    · exact Or.inr (Or.inr ⟨(cap 17 3 (by decide)).trans h7.1,h7.2.1⟩)
  have bformula : tailCell k R 17 2=
      3+2*tailLow k R 13 2+tailLow k R 15 3+
      (tailCell k R 16 1+tailLow k R 16 1)/10+tailCell k R 16 1%10 := by
    simpa only [low16] using beq
  have req : tailLow k R 17 3=(tailCell k R 17 2+tailLow k R 17 2)/10 := by
    simpa only [Nat.reduceAdd] using tr.low 17 2 (by decide)
  have noBad : ¬(tailCell k R 13 1=9 ∨ tailCell k R 13 1=17 ∨
      (tailCell k R 13 1=12 ∧ tailLow k R 13 1=1) ∨
      (tailCell k R 13 1=13 ∧ tailLow k R 13 1=0) ∨
      (tailCell k R 13 1=14 ∧ tailLow k R 13 1=1)) := by
    intro bad
    exact forbidden_fifth_arithmetic
      (tailCell k R 13 1) (tailLow k R 13 1) (tailLow k R 14 1)
      (tailLow k R 15 2) (tailLow k R 16 1) (tailLow k R 17 2)
      (tailLow k R 13 2) (tailCell k R 14 1) (tailLow k R 14 2)
      (tailCell k R 15 2) (tailLow k R 15 3) (tailCell k R 16 1)
      (tailCell k R 17 2) (tailCell k R 17 3) (tailLow k R 17 3)
      (tr.low_bound 13 1) (tr.low_bound 14 1) (tr.low_bound 15 2)
      (tr.low_bound 16 1) (tr.low_bound 17 2)
      seq Ueq qeq Ceq veq Deq bformula third req coarse bad
  have bit := tr.low_bound 13 1
  have necessary : tailCell k R 13 1≠9 ∧ tailCell k R 13 1≠17 ∧
      (tailCell k R 13 1=12 → tailLow k R 13 1=0) ∧
      (tailCell k R 13 1=13 → tailLow k R 13 1=1) ∧
      (tailCell k R 13 1=14 → tailLow k R 13 1=0) :=
    repair_necessary (tailCell k R 13 1) (tailLow k R 13 1) bit noBad
  simpa only [cap 13 1 (by decide)] using necessary

private theorem source_sixth_refinement (z c b y : Nat)
    (hzlo : 9≤z) (hzhi : z≤14) (hc : c≤1) (hb : b≤9)
    (image : b=(z+c)%10+z%10) (fifth : y=9+(b+1)%10)
    (not9 : y≠9) (not17 : y≠17) :
    10≤z ∧ ((z=13 ∨ z=14) → c=0) := by
  have bits : c=0 ∨ c=1 := by omega
  have no9 : z≠9 := by
    intro hz
    rcases bits with hc0 | hc1
    · have b18 : b=18 := by simpa only [hz,hc0] using image
      omega
    · have b9 : b=9 := by simpa only [hz,hc1] using image
      exact not9 (by simpa only [b9] using fifth)
  refine ⟨by omega,?_⟩
  intro high
  rcases bits with hc0 | hc1
  · exact hc0
  · rcases high with hz13 | hz14
    · have b7 : b=7 := by simpa only [hz13,hc1] using image
      exact False.elim (not17 (by simpa only [b7] using fifth))
    · have b9 : b=9 := by simpa only [hz14,hc1] using image
      exact False.elim (not9 (by simpa only [b9] using fifth))

/-- Both surviving phase9 arms may consume this SAME common phase11 tail result. -/
theorem returning_phase_eleven_nine_sixth_restrictions
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (a1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 4=6)
    (a3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 2=2)
    (a5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 1=5)
    (inlet11 : fifthLastLowAtEleven k R=1) :
    10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6≤14 ∧
    ((NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=13 ∨
      NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 11 6=14) →
      tailLow k R 11 0=0) := by
  rcases returning_phase_eleven_nine_varying_fifth_profile
    k R hk h hw a1 a2 a3 a4 a5 inlet11 with
    ⟨_,zlo,zhi,bhi,image,fifth,t2,t3,t4,t5⟩
  have restricted := returning_phase_thirteen_varying_fifth_restrictions
    k R hk h hw t2 t3 t4 t5
  have refined := source_sixth_refinement _ _ _ _ zlo zhi
    ((actual_tail_trace k R hk h hw).low_bound 11 0)
    bhi image fifth restricted.1 restricted.2.1
  exact ⟨refined.1,zhi,refined.2⟩

#print axioms returning_phase_thirteen_varying_fifth_restrictions
#print axioms returning_phase_eleven_nine_sixth_restrictions
end NeutralNineCap.EightBulkThirteenVaryingFifthRestriction
