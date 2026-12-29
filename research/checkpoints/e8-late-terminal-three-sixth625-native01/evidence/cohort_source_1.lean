import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! The actual phase11 last-six [9,9,6,6,2,5] obstruction.
Both sixth entering low carries remain explicit: low11=1 and low12=0.
The factored phase13-last-five range is shared without an occurrence claim.
This module imports only the accepted-foundation Boundary source cohort;
no Q13 or Q18 provider is imported.

SOURCE_ONLY_UNCOMPILED. No compiler, kernel or runtime claim is made.
-/
namespace NeutralNineCap.EightBulkDoubleNineLateObstruction

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkWidthTwoScalarObstruction
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem bit_cases (a : Nat) (h : a≤1) : a=0 ∨ a=1 := by
  omega

private theorem small_scan (a l : Nat) (ha : a≤8) (hl : l≤1) :
    (a+l)/10=0 := by
  omega

private theorem large_scan (a l : Nat) (ha : 10≤a) (hb : a≤18)
    (hl : l≤1) : (a+l)/10=1 := by
  omega

private theorem fourteen_pair_arithmetic (a b l x y : Nat)
    (hl : l≤1) (hp : (a=18 ∧ b=6) ∨ (a=9 ∧ b=7))
    (hx : x=(b+(a+l)/10)%10+a%10)
    (hy : y=4+(b+1)%10) :
    (x=15 ∧ y=11) ∨ (x=16 ∧ y=12) ∨ (x=17 ∧ y=12) := by
  rcases hp with hp | hp
  · rcases hp with ⟨rfl,rfl⟩
    omega
  · rcases hp with ⟨rfl,rfl⟩
    omega

private theorem fifteen_pair_bounds (a b : Nat)
    (hp : (a=15 ∧ b=11) ∨ (a=16 ∧ b=12) ∨ (a=17 ∧ b=12)) :
    15≤a ∧ a≤17 ∧ 11≤b ∧ b≤12 := by
  omega

private theorem fifteen_pair_arithmetic (a b c r s : Nat)
    (hc : c≤1)
    (hp : (a=15 ∧ b=11) ∨ (a=16 ∧ b=12) ∨ (a=17 ∧ b=12))
    (hr : r=(a+c)%10+(a+1)%10)
    (hs : s=(b+1)%10+(b+1)%10) :
    (11≤r ∧ r≤12 ∧ s=4) ∨ (13≤r ∧ r≤16 ∧ s=6) := by
  omega

private theorem sixteen_pair_bounds (r s : Nat)
    (hp : (11≤r ∧ r≤12 ∧ s=4) ∨ (13≤r ∧ r≤16 ∧ s=6)) :
    11≤r ∧ r≤16 ∧ s≤8 := by
  omega

private theorem sixteen_pair_arithmetic (r s l x y z : Nat)
    (hl : l≤1)
    (hp : (11≤r ∧ r≤12 ∧ s=4) ∨ (13≤r ∧ r≤16 ∧ s=6))
    (hx : x=(s+1)%10+r%10) (hy : y=1+s%10)
    (hz : z=(x+l)/10) : (y=5 ∧ z=0) ∨ (y=7 ∧ z=1) := by
  omega

private theorem nineteen_twenty_one_arithmetic (p l m r y : Nat)
    (hp : p=2 ∨ p=7) (hl : l≤1) (hm : m≤1)
    (hr : r=(p+l)%10+p%10)
    (hy : y=(4+(r+m)/10)%10+r%10) : 8≤y ∧ y≤10 := by
  omega

private theorem phase_twelve_of_double_nine
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 11 0=9 ∧ A 11 1=9 ∧ A 11 2=6 ∧
      A 11 3=6 ∧ A 11 4=2 ∧ A 11 5=5)
    (l0 : L 11 0=1) :
    A 12 0=9 ∧ A 12 1=9 ∧ A 12 2=13 ∧
      A 12 3=12 ∧ A 12 4=4 ∧ A 12 5=10 := by
  rcases start with ⟨a0,a1,a2,a3,a4,a5⟩
  have h6 : H 11 6=0 := tr.high_end 11
  have h5 : H 11 5=0 := by
    simpa only [a5,h6] using tr.high 11 5 (by decide)
  have h4 : H 11 4=0 := by
    simpa only [a4,h5] using tr.high 11 4 (by decide)
  have h3 : H 11 3=0 := by
    simpa only [a3,h4] using tr.high 11 3 (by decide)
  have h2 : H 11 2=0 := by
    simpa only [a2,h3] using tr.high 11 2 (by decide)
  have h1 : H 11 1=0 := by
    simpa only [a1,h2] using tr.high 11 1 (by decide)
  have h0 : H 11 0=0 := by
    simpa only [a0,h1] using tr.high 11 0 (by decide)
  have l1 : L 11 1=1 := by
    simpa only [a0,l0] using tr.low 11 0 (by decide)
  have l2 : L 11 2=1 := by
    simpa only [a1,l1] using tr.low 11 1 (by decide)
  have l3 : L 11 3=0 := by
    simpa only [a2,l2] using tr.low 11 2 (by decide)
  have l4 : L 11 4=0 := by
    simpa only [a3,l3] using tr.low 11 3 (by decide)
  have l5 : L 11 5=0 := by
    simpa only [a4,l4] using tr.low 11 4 (by decide)
  have l6 : L 11 6=0 := by
    simpa only [a5,l5] using tr.low 11 5 (by decide)
  have b0 : A 12 0=9 := by
    simpa only [a0,l0,h1] using tr.odd 11 (by decide) 0 (by decide)
  have b1 : A 12 1=9 := by
    simpa only [a1,l1,h2] using tr.odd 11 (by decide) 1 (by decide)
  have b2 : A 12 2=13 := by
    simpa only [a2,l2,h3] using tr.odd 11 (by decide) 2 (by decide)
  have b3 : A 12 3=12 := by
    simpa only [a3,l3,h4] using tr.odd 11 (by decide) 3 (by decide)
  have b4 : A 12 4=4 := by
    simpa only [a4,l4,h5] using tr.odd 11 (by decide) 4 (by decide)
  have b5 : A 12 5=10 := by
    simpa only [a5,l5,h6] using tr.odd 11 (by decide) 5 (by decide)
  exact ⟨b0,b1,b2,b3,b4,b5⟩

private theorem phase_thirteen_of_twelve
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 12 0=9 ∧ A 12 1=9 ∧ A 12 2=13 ∧
      A 12 3=12 ∧ A 12 4=4 ∧ A 12 5=10)
    (l0 : L 12 0=0) :
    A 13 1=9 ∧ A 13 2=3 ∧ A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5 := by
  rcases start with ⟨a0,a1,a2,a3,a4,a5⟩
  have h6 : H 12 6=1 := tr.high_end 12
  have h5 : H 12 5=1 := by
    simpa only [a5,h6] using tr.high 12 5 (by decide)
  have h4 : H 12 4=0 := by
    simpa only [a4,h5] using tr.high 12 4 (by decide)
  have h3 : H 12 3=1 := by
    simpa only [a3,h4] using tr.high 12 3 (by decide)
  have h2 : H 12 2=1 := by
    simpa only [a2,h3] using tr.high 12 2 (by decide)
  have h1 : H 12 1=1 := by
    simpa only [a1,h2] using tr.high 12 1 (by decide)
  have h0 : H 12 0=1 := by
    simpa only [a0,h1] using tr.high 12 0 (by decide)
  have l1 : L 12 1=0 := by
    simpa only [a0,l0] using tr.low 12 0 (by decide)
  have l2 : L 12 2=0 := by
    simpa only [a1,l1] using tr.low 12 1 (by decide)
  have l3 : L 12 3=1 := by
    simpa only [a2,l2] using tr.low 12 2 (by decide)
  have l4 : L 12 4=1 := by
    simpa only [a3,l3] using tr.low 12 3 (by decide)
  have l5 : L 12 5=0 := by
    simpa only [a4,l4] using tr.low 12 4 (by decide)
  have l6 : L 12 6=1 := by
    simpa only [a5,l5] using tr.low 12 5 (by decide)
  have b1 : A 13 1=9 := by
    simpa only [a1,l1,a0,h1] using tr.even 12 (by decide) 1 (by decide) (by decide)
  have b2 : A 13 2=3 := by
    simpa only [a2,l2,a1,h2] using tr.even 12 (by decide) 2 (by decide) (by decide)
  have b3 : A 13 3=7 := by
    simpa only [a3,l3,a2,h3] using tr.even 12 (by decide) 3 (by decide) (by decide)
  have b4 : A 13 4=7 := by
    simpa only [a4,l4,a3,h4] using tr.even 12 (by decide) 4 (by decide) (by decide)
  have b5 : A 13 5=5 := by
    simpa only [a5,l5,a4,h5] using tr.even 12 (by decide) 5 (by decide) (by decide)
  exact ⟨b1,b2,b3,b4,b5⟩

private theorem phase_fourteen_of_thirteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 13 1=9 ∧ A 13 2=3 ∧ A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5) :
    ((A 14 1=18 ∧ A 14 2=6) ∨ (A 14 1=9 ∧ A 14 2=7)) ∧
      A 14 3=14 ∧ A 14 4=14 ∧ A 14 5=10 := by
  rcases start with ⟨a1,a2,a3,a4,a5⟩
  rcases bit_cases (L 13 1) (tr.low_bound 13 1) with l1 | l1
  · have out : A 14 1=18 ∧ A 14 2=6 ∧ A 14 3=14 ∧ A 14 4=14 ∧ A 14 5=10 := by
      have h6 : H 13 6=0 := tr.high_end 13
      have h5 : H 13 5=0 := by
        simpa only [a5,h6] using tr.high 13 5 (by decide)
      have h4 : H 13 4=0 := by
        simpa only [a4,h5] using tr.high 13 4 (by decide)
      have h3 : H 13 3=0 := by
        simpa only [a3,h4] using tr.high 13 3 (by decide)
      have h2 : H 13 2=0 := by
        simpa only [a2,h3] using tr.high 13 2 (by decide)
      have h1 : H 13 1=0 := by
        simpa only [a1,h2] using tr.high 13 1 (by decide)
      have l2 : L 13 2=0 := by
        simpa only [a1,l1] using tr.low 13 1 (by decide)
      have l3 : L 13 3=0 := by
        simpa only [a2,l2] using tr.low 13 2 (by decide)
      have l4 : L 13 4=0 := by
        simpa only [a3,l3] using tr.low 13 3 (by decide)
      have l5 : L 13 5=0 := by
        simpa only [a4,l4] using tr.low 13 4 (by decide)
      have l6 : L 13 6=0 := by
        simpa only [a5,l5] using tr.low 13 5 (by decide)
      have b1 : A 14 1=18 := by
        simpa only [a1,l1,h2] using tr.odd 13 (by decide) 1 (by decide)
      have b2 : A 14 2=6 := by
        simpa only [a2,l2,h3] using tr.odd 13 (by decide) 2 (by decide)
      have b3 : A 14 3=14 := by
        simpa only [a3,l3,h4] using tr.odd 13 (by decide) 3 (by decide)
      have b4 : A 14 4=14 := by
        simpa only [a4,l4,h5] using tr.odd 13 (by decide) 4 (by decide)
      have b5 : A 14 5=10 := by
        simpa only [a5,l5,h6] using tr.odd 13 (by decide) 5 (by decide)
      exact ⟨b1,b2,b3,b4,b5⟩
    rcases out with ⟨b1,b2,b3,b4,b5⟩
    exact ⟨Or.inl ⟨b1,b2⟩,b3,b4,b5⟩
  · have out : A 14 1=9 ∧ A 14 2=7 ∧ A 14 3=14 ∧ A 14 4=14 ∧ A 14 5=10 := by
      have h6 : H 13 6=0 := tr.high_end 13
      have h5 : H 13 5=0 := by
        simpa only [a5,h6] using tr.high 13 5 (by decide)
      have h4 : H 13 4=0 := by
        simpa only [a4,h5] using tr.high 13 4 (by decide)
      have h3 : H 13 3=0 := by
        simpa only [a3,h4] using tr.high 13 3 (by decide)
      have h2 : H 13 2=0 := by
        simpa only [a2,h3] using tr.high 13 2 (by decide)
      have h1 : H 13 1=0 := by
        simpa only [a1,h2] using tr.high 13 1 (by decide)
      have l2 : L 13 2=1 := by
        simpa only [a1,l1] using tr.low 13 1 (by decide)
      have l3 : L 13 3=0 := by
        simpa only [a2,l2] using tr.low 13 2 (by decide)
      have l4 : L 13 4=0 := by
        simpa only [a3,l3] using tr.low 13 3 (by decide)
      have l5 : L 13 5=0 := by
        simpa only [a4,l4] using tr.low 13 4 (by decide)
      have l6 : L 13 6=0 := by
        simpa only [a5,l5] using tr.low 13 5 (by decide)
      have b1 : A 14 1=9 := by
        simpa only [a1,l1,h2] using tr.odd 13 (by decide) 1 (by decide)
      have b2 : A 14 2=7 := by
        simpa only [a2,l2,h3] using tr.odd 13 (by decide) 2 (by decide)
      have b3 : A 14 3=14 := by
        simpa only [a3,l3,h4] using tr.odd 13 (by decide) 3 (by decide)
      have b4 : A 14 4=14 := by
        simpa only [a4,l4,h5] using tr.odd 13 (by decide) 4 (by decide)
      have b5 : A 14 5=10 := by
        simpa only [a5,l5,h6] using tr.odd 13 (by decide) 5 (by decide)
      exact ⟨b1,b2,b3,b4,b5⟩
    rcases out with ⟨b1,b2,b3,b4,b5⟩
    exact ⟨Or.inr ⟨b1,b2⟩,b3,b4,b5⟩

private theorem phase_fifteen_of_fourteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : ((A 14 1=18 ∧ A 14 2=6) ∨ (A 14 1=9 ∧ A 14 2=7)) ∧
      A 14 3=14 ∧ A 14 4=14 ∧ A 14 5=10) :
    ((A 15 2=15 ∧ A 15 3=11) ∨ (A 15 2=16 ∧ A 15 3=12) ∨
      (A 15 2=17 ∧ A 15 3=12)) ∧ A 15 4=10 ∧ A 15 5=6 := by
  rcases start with ⟨pair,a3,a4,a5⟩
  have bs : A 14 2≤8 := by
    rcases pair with hp | hp
    · simpa only [hp.2] using (by decide : 6≤8)
    · simpa only [hp.2] using (by decide : 7≤8)
  have h6 : H 14 6=0 := tr.high_end 14
  have h5 : H 14 5=1 := by
    simpa only [a5,h6] using tr.high 14 5 (by decide)
  have h4 : H 14 4=1 := by
    simpa only [a4,h5] using tr.high 14 4 (by decide)
  have h3 : H 14 3=1 := by
    simpa only [a3,h4] using tr.high 14 3 (by decide)
  have h2raw : H 14 2=(A 14 2+1)/10 := by
    simpa only [h3] using tr.high 14 2 (by decide)
  have h2 : H 14 2=0 := h2raw.trans
    (small_scan (A 14 2) 1 bs (by decide))
  have l2 := tr.low 14 1 (by decide)
  have l3 : L 14 3=0 :=
    (tr.low 14 2 (by decide)).trans
      (small_scan (A 14 2) (L 14 2) bs (tr.low_bound 14 2))
  have l4 : L 14 4=1 := by
    simpa only [a3,l3] using tr.low 14 3 (by decide)
  have l5 : L 14 5=1 := by
    simpa only [a4,l4] using tr.low 14 4 (by decide)
  have pair15 := fourteen_pair_arithmetic
    (A 14 1) (A 14 2) (L 14 1) (A 15 2) (A 15 3)
    (tr.low_bound 14 1) pair
    (by simpa only [l2,h2,Nat.add_zero] using tr.even 14 (by decide) 2 (by decide) (by decide))
    (by simpa only [a3,l3,h3] using tr.even 14 (by decide) 3 (by decide) (by decide))
  have b4 : A 15 4=10 := by
    simpa only [a4,l4,a3,h4] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have b5 : A 15 5=6 := by
    simpa only [a5,l5,a4,h5] using tr.even 14 (by decide) 5 (by decide) (by decide)
  exact ⟨pair15,b4,b5⟩

private theorem phase_sixteen_of_fifteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : ((A 15 2=15 ∧ A 15 3=11) ∨ (A 15 2=16 ∧ A 15 3=12) ∨
      (A 15 2=17 ∧ A 15 3=12)) ∧ A 15 4=10 ∧ A 15 5=6) :
    ((11≤A 16 1 ∧ A 16 1≤12 ∧ A 16 2=4) ∨
      (13≤A 16 1 ∧ A 16 1≤16 ∧ A 16 2=6)) ∧
      A 16 3=1 ∧ A 16 4=13 ∧ A 16 5=10 := by
  rcases start with ⟨pair,a4,a5⟩
  rcases fifteen_pair_bounds (A 15 2) (A 15 3) pair with ⟨al,au,bl,bu⟩
  have h6 : H 15 6=0 := tr.high_end 15
  have h5 : H 15 5=0 := by
    simpa only [a5,h6] using tr.high 15 5 (by decide)
  have h4 : H 15 4=1 := by
    simpa only [a4,h5] using tr.high 15 4 (by decide)
  have h3raw : H 15 3=(A 15 3+1)/10 := by
    simpa only [h4] using tr.high 15 3 (by decide)
  have h3 : H 15 3=1 := h3raw.trans
    (large_scan (A 15 3) 1 (Nat.le_trans (by decide : 10≤11) bl)
      (Nat.le_trans bu (by decide : 12≤18)) (by decide))
  have l3 : L 15 3=1 := (tr.low 15 2 (by decide)).trans
    (large_scan (A 15 2) (L 15 2) (Nat.le_trans (by decide : 10≤15) al)
      (Nat.le_trans au (by decide : 17≤18)) (tr.low_bound 15 2))
  have l4raw : L 15 4=(A 15 3+1)/10 := by
    simpa only [l3] using tr.low 15 3 (by decide)
  have l4 : L 15 4=1 := l4raw.trans
    (large_scan (A 15 3) 1 (Nat.le_trans (by decide : 10≤11) bl)
      (Nat.le_trans bu (by decide : 12≤18)) (by decide))
  have l5 : L 15 5=1 := by
    simpa only [a4,l4] using tr.low 15 4 (by decide)
  have l6 : L 15 6=0 := by
    simpa only [a5,l5] using tr.low 15 5 (by decide)
  have pair16 := fifteen_pair_arithmetic
    (A 15 2) (A 15 3) (L 15 2) (A 16 1) (A 16 2)
    (tr.low_bound 15 2) pair
    (by simpa only [h3] using tr.crop15 1 (by decide))
    (by simpa only [l3,h4] using tr.crop15 2 (by decide))
  have b3 : A 16 3=1 := by
    simpa only [a4,l4,h5] using tr.crop15 3 (by decide)
  have b4 : A 16 4=13 := by
    simpa only [a5,l5,h6] using tr.crop15 4 (by decide)
  have b5 : A 16 5=10 := by
    simpa only [l6] using tr.pad15
  exact ⟨pair16,b3,b4,b5⟩

private theorem phase_seventeen_of_sixteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : ((11≤A 16 1 ∧ A 16 1≤12 ∧ A 16 2=4) ∨
      (13≤A 16 1 ∧ A 16 1≤16 ∧ A 16 2=6)) ∧
      A 16 3=1 ∧ A 16 4=13 ∧ A 16 5=10) :
    ((A 17 3=5 ∧ L 17 3=0) ∨ (A 17 3=7 ∧ L 17 3=1)) ∧
      A 17 4=5 ∧ A 17 5=5 := by
  rcases start with ⟨pair,a3,a4,a5⟩
  rcases sixteen_pair_bounds (A 16 1) (A 16 2) pair with ⟨rl,ru,ss⟩
  have h6 : H 16 6=1 := tr.high_end 16
  have h5 : H 16 5=1 := by
    simpa only [a5,h6] using tr.high 16 5 (by decide)
  have h4 : H 16 4=1 := by
    simpa only [a4,h5] using tr.high 16 4 (by decide)
  have h3 : H 16 3=0 := by
    simpa only [a3,h4] using tr.high 16 3 (by decide)
  have h2raw : H 16 2=(A 16 2+0)/10 := by
    simpa only [h3] using tr.high 16 2 (by decide)
  have h2 : H 16 2=0 := h2raw.trans
    (small_scan (A 16 2) 0 ss (by decide))
  have l2 : L 16 2=1 := (tr.low 16 1 (by decide)).trans
    (large_scan (A 16 1) (L 16 1) (Nat.le_trans (by decide : 10≤11) rl)
      (Nat.le_trans ru (by decide : 16≤18)) (tr.low_bound 16 1))
  have l3raw : L 16 3=(A 16 2+1)/10 := by
    simpa only [l2] using tr.low 16 2 (by decide)
  have l3 : L 16 3=0 := l3raw.trans
    (small_scan (A 16 2) 1 ss (by decide))
  have l4 : L 16 4=0 := by
    simpa only [a3,l3] using tr.low 16 3 (by decide)
  have l5 : L 16 5=1 := by
    simpa only [a4,l4] using tr.low 16 4 (by decide)
  have pair17 := sixteen_pair_arithmetic
    (A 16 1) (A 16 2) (L 17 2) (A 17 2) (A 17 3) (L 17 3)
    (tr.low_bound 17 2) pair
    (by simpa only [l2,h2,Nat.add_zero] using tr.even 16 (by decide) 2 (by decide) (by decide))
    (by simpa only [a3,l3,h3,Nat.add_zero] using tr.even 16 (by decide) 3 (by decide) (by decide))
    (tr.low 17 2 (by decide))
  have b4 : A 17 4=5 := by
    simpa only [a4,l4,a3,h4] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have b5 : A 17 5=5 := by
    simpa only [a5,l5,a4,h5] using tr.even 16 (by decide) 5 (by decide) (by decide)
  exact ⟨pair17,b4,b5⟩

private theorem phase_eighteen_of_seventeen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : ((A 17 3=5 ∧ L 17 3=0) ∨ (A 17 3=7 ∧ L 17 3=1)) ∧
      A 17 4=5 ∧ A 17 5=5) :
    (A 18 3=10 ∨ A 18 3=15) ∧ A 18 4=10 ∧ A 18 5=10 := by
  rcases start with ⟨pair,a4,a5⟩
  rcases pair with ⟨a3,l3⟩ | ⟨a3,l3⟩
  · have out : A 18 3=10 ∧ A 18 4=10 ∧ A 18 5=10 := by
      have h6 : H 17 6=0 := tr.high_end 17
      have h5 : H 17 5=0 := by
        simpa only [a5,h6] using tr.high 17 5 (by decide)
      have h4 : H 17 4=0 := by
        simpa only [a4,h5] using tr.high 17 4 (by decide)
      have h3 : H 17 3=0 := by
        simpa only [a3,h4] using tr.high 17 3 (by decide)
      have l4 : L 17 4=0 := by
        simpa only [a3,l3] using tr.low 17 3 (by decide)
      have l5 : L 17 5=0 := by
        simpa only [a4,l4] using tr.low 17 4 (by decide)
      have l6 : L 17 6=0 := by
        simpa only [a5,l5] using tr.low 17 5 (by decide)
      have b3 : A 18 3=10 := by
        simpa only [a3,l3,h4] using tr.odd 17 (by decide) 3 (by decide)
      have b4 : A 18 4=10 := by
        simpa only [a4,l4,h5] using tr.odd 17 (by decide) 4 (by decide)
      have b5 : A 18 5=10 := by
        simpa only [a5,l5,h6] using tr.odd 17 (by decide) 5 (by decide)
      exact ⟨b3,b4,b5⟩
    rcases out with ⟨b3,b4,b5⟩
    exact ⟨Or.inl b3,b4,b5⟩
  · have out : A 18 3=15 ∧ A 18 4=10 ∧ A 18 5=10 := by
      have h6 : H 17 6=0 := tr.high_end 17
      have h5 : H 17 5=0 := by
        simpa only [a5,h6] using tr.high 17 5 (by decide)
      have h4 : H 17 4=0 := by
        simpa only [a4,h5] using tr.high 17 4 (by decide)
      have h3 : H 17 3=0 := by
        simpa only [a3,h4] using tr.high 17 3 (by decide)
      have l4 : L 17 4=0 := by
        simpa only [a3,l3] using tr.low 17 3 (by decide)
      have l5 : L 17 5=0 := by
        simpa only [a4,l4] using tr.low 17 4 (by decide)
      have l6 : L 17 6=0 := by
        simpa only [a5,l5] using tr.low 17 5 (by decide)
      have b3 : A 18 3=15 := by
        simpa only [a3,l3,h4] using tr.odd 17 (by decide) 3 (by decide)
      have b4 : A 18 4=10 := by
        simpa only [a4,l4,h5] using tr.odd 17 (by decide) 4 (by decide)
      have b5 : A 18 5=10 := by
        simpa only [a5,l5,h6] using tr.odd 17 (by decide) 5 (by decide)
      exact ⟨b3,b4,b5⟩
    rcases out with ⟨b3,b4,b5⟩
    exact ⟨Or.inr b3,b4,b5⟩

private theorem phase_nineteen_of_eighteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : (A 18 3=10 ∨ A 18 3=15) ∧ A 18 4=10 ∧ A 18 5=10) :
    (A 19 4=2 ∨ A 19 4=7) ∧ A 19 5=2 := by
  rcases start with ⟨pair,a4,a5⟩
  have bounds : 10≤A 18 3 ∧ A 18 3≤18 := by
    rcases pair with hh | hh
    · simpa only [hh] using (by decide : 10≤10 ∧ 10≤18)
    · simpa only [hh] using (by decide : 10≤15 ∧ 15≤18)
  have h6 : H 18 6=0 := tr.high_end 18
  have h5 : H 18 5=1 := by
    simpa only [a5,h6] using tr.high 18 5 (by decide)
  have h4 : H 18 4=1 := by
    simpa only [a4,h5] using tr.high 18 4 (by decide)
  have l4 : L 18 4=1 := (tr.low 18 3 (by decide)).trans
    (large_scan (A 18 3) (L 18 3) bounds.1 bounds.2 (tr.low_bound 18 3))
  have l5 : L 18 5=1 := by
    simpa only [a4,l4] using tr.low 18 4 (by decide)
  have b4 : A 19 4=2 ∨ A 19 4=7 := by
    rcases pair with a3 | a3
    · exact Or.inl (by
        simpa only [a4,l4,a3,h4] using tr.even 18 (by decide) 4 (by decide) (by decide))
    · exact Or.inr (by
        simpa only [a4,l4,a3,h4] using tr.even 18 (by decide) 4 (by decide) (by decide))
  have b5 : A 19 5=2 := by
    simpa only [a5,l5,a4,h5] using tr.even 18 (by decide) 5 (by decide) (by decide)
  exact ⟨b4,b5⟩

private theorem phase_twenty_one_of_nineteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : (A 19 4=2 ∨ A 19 4=7) ∧ A 19 5=2) :
    8≤A 21 5 ∧ A 21 5≤10 := by
  rcases start with ⟨pair,a5⟩
  have ps : A 19 4≤8 := by
    rcases pair with hh | hh
    · simpa only [hh] using (by decide : 2≤8)
    · simpa only [hh] using (by decide : 7≤8)
  have h6 : H 19 6=0 := tr.high_end 19
  have h5 : H 19 5=0 := by
    simpa only [a5,h6] using tr.high 19 5 (by decide)
  have h4raw : H 19 4=(A 19 4+0)/10 := by
    simpa only [h5] using tr.high 19 4 (by decide)
  have h4 : H 19 4=0 := h4raw.trans
    (small_scan (A 19 4) 0 ps (by decide))
  have l5 : L 19 5=0 := (tr.low 19 4 (by decide)).trans
    (small_scan (A 19 4) (L 19 4) ps (tr.low_bound 19 4))
  have b4 : A 20 4=(A 19 4+L 19 4)%10+(A 19 4)%10 := by
    simpa only [h5,Nat.add_zero] using tr.odd 19 (by decide) 4 (by decide)
  have b5 : A 20 5=4 := by
    simpa only [a5,l5,h6] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by
    simpa only [b5,h206] using tr.high 20 5 (by decide)
  have l205 := tr.low 20 4 (by decide)
  exact nineteen_twenty_one_arithmetic
    (A 19 4) (L 19 4) (L 20 4) (A 20 4) (A 21 5)
    pair (tr.low_bound 19 4) (tr.low_bound 20 4) b4
    (by simpa only [b5,l205,h205,Nat.add_zero] using
      tr.even 20 (by decide) 5 (by decide) (by decide))

/-- This generic consequence leaves every unlisted entering carry free,
subject only to the exact fields of TailTrace. -/
theorem phase_thirteen_nine_to_twenty_one_range
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 13 1=9 ∧ A 13 2=3 ∧ A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5) :
    8≤A 21 5 ∧ A 21 5≤10 := by
  have r14 := phase_fourteen_of_thirteen A L H tr start
  have r15 := phase_fifteen_of_fourteen A L H tr r14
  have r16 := phase_sixteen_of_fifteen A L H tr r15
  have r17 := phase_seventeen_of_sixteen A L H tr r16
  have r18 := phase_eighteen_of_seventeen A L H tr r17
  have r19 := phase_nineteen_of_eighteen A L H tr r18
  exact phase_twenty_one_of_nineteen A L H tr r19

private theorem double_nine_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 11 0=9 ∧ A 11 1=9 ∧ A 11 2=6 ∧
      A 11 3=6 ∧ A 11 4=2 ∧ A 11 5=5)
    (hl11 : L 11 0=1) (hl12 : L 12 0=0) : False := by
  have r12 := phase_twelve_of_double_nine A L H tr start hl11
  have r13 := phase_thirteen_of_twelve A L H tr r12 hl12
  have r21 := phase_thirteen_nine_to_twenty_one_range A L H tr r13
  exact late_eight_ten_impossible A L H tr r21

/-- A genuine full-row obstruction: the exact phase11 last six cells and
both entering low carries remain explicit. No local-state occurrence is
assumed. Crop15, crop22 and terminal24 belong to this SAME returning trace. -/
theorem returning_phase_eleven_double_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (ha : capCell k R 11 6=9) (hb : capCell k R 11 5=9)
    (hc : capCell k R 11 4=6) (hd : capCell k R 11 3=6)
    (he : capCell k R 11 2=2) (hf : capCell k R 11 1=5)
    (hl11 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      (2+(R 0).length)=1)
    (hl12 : lowAt (fullRow k R 12) (rightFrameAt 12).lowIn
      (2+(R 0).length)=0) : False := by
  have start : tailCell k R 11 0=9 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(actual_tail_cap k R hw 11 0 (by decide)).trans ha,
     (actual_tail_cap k R hw 11 1 (by decide)).trans hb,
     (actual_tail_cap k R hw 11 2 (by decide)).trans hc,
     (actual_tail_cap k R hw 11 3 (by decide)).trans hd,
     (actual_tail_cap k R hw 11 4 (by decide)).trans he,
     (actual_tail_cap k R hw 11 5 (by decide)).trans hf⟩
  exact double_nine_impossible (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw) start
    (by simpa only [tailLow,Nat.add_zero] using hl11)
    (by simpa only [tailLow,Nat.add_zero] using hl12)

#print axioms phase_thirteen_nine_to_twenty_one_range
#print axioms returning_phase_eleven_double_nine_impossible
end NeutralNineCap.EightBulkDoubleNineLateObstruction
