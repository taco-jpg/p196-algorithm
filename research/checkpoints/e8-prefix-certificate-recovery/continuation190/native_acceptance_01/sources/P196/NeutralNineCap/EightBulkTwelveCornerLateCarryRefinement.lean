import P196.NeutralNineCap.EightBulkLateTerminalBoundary

/-! New necessary carry conditions for the SAME returning trace.
The phase13 suffixes [8,15,3,7,7,5] and [9,15,3,7,7,5] are not
asserted impossible: their bounded projections retain states. The new
conclusion is an actual inlet restriction, propagated through crop15
and checked against the existing phase21 terminal classification.
All unlisted entering low carries remain arbitrary binary actual scans.

The phase11 bridge treats the seventh coefficient 11, outside the
previous C12 seventh-corner exclusion. Only the pending Boundary module
is imported; its accepted foundational closure is unchanged.

SOURCE_ONLY_UNCOMPILED. No actual-return example, runtime map, compiler
success, kernel acceptance, or resource improvement is claimed.
-/
namespace NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Correlated necessary conditions; no sufficiency or realizability. -/
def C12LateCarryProfile (x l13 a16 l15 a17 l17 : Nat) : Prop :=
  (x=8 ∧ a16=18 ∧ a17=14 ∧ l17=1 ∧ (l13=0 → l15=1)) ∨
  (x=9 ∧ l13=1)

private theorem bit_cases (x : Nat) (h : x≤1) : x=0 ∨ x=1 := by
  omega

private theorem small_carry_zero (a l : Nat) (ha : a≤8) (hl : l≤1) :
    (a+l)/10=0 := by
  omega

private theorem middle_carry_one (a l : Nat)
    (ha : 10≤a) (hb : a≤18) (hl : l≤1) : (a+l)/10=1 := by
  omega

private theorem forbidden_seventeen_odd (a l : Nat) (hl : l≤1)
    (h : a=13 ∨ (a=14 ∧ l=0)) :
    6≤(a+l)%10+a%10 ∧ (a+l)%10+a%10≤8 := by
  omega

private theorem even_six_to_eight (a : Nat) (ha : 6≤a) (hb : a≤8) :
    10≤13%10+(a+1)%10 ∧ 13%10+(a+1)%10≤12 := by
  omega

private theorem six_not_allowed (a : Nat)
    (h : a=0 ∨ a=2 ∨ a=5 ∨ a=7) : a≠6 := by
  omega

/-- A new reusable restriction on the phase17 four-cell suffix. -/
private theorem trace_forbidden_seventeen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (a3 : A 17 3=6) (a4 : A 17 4=5) (a5 : A 17 5=5)
    (bad : A 17 2=13 ∨ (A 17 2=14 ∧ L 17 2=0)) : False := by
  have h176 : H 17 6=0 := tr.high_end 17
  have h175 : H 17 5=0 := by
    simpa only [a5,h176] using tr.high 17 5 (by decide)
  have h174 : H 17 4=0 := by
    simpa only [a4,h175] using tr.high 17 4 (by decide)
  have h173 : H 17 3=0 := by
    simpa only [a3,h174] using tr.high 17 3 (by decide)
  have arange : 10≤A 17 2 ∧ A 17 2≤18 := by
    rcases bad with ha | ⟨ha,_⟩ <;> rw [ha] <;> decide
  have l173 : L 17 3=1 :=
    (tr.low 17 2 (by decide)).trans
      (middle_carry_one _ _ arange.1 arange.2 (tr.low_bound 17 2))
  have l174 : L 17 4=0 := by
    simpa only [a3,l173] using tr.low 17 3 (by decide)
  have l175 : L 17 5=0 := by
    simpa only [a4,l174] using tr.low 17 4 (by decide)
  have b2 : 6≤A 18 2 ∧ A 18 2≤8 := by
    rw [tr.odd 17 (by decide) 2 (by decide),h173,Nat.add_zero]
    exact forbidden_seventeen_odd _ _ (tr.low_bound 17 2) bad
  have b3 : A 18 3=13 := by
    simpa only [a3,l173,h174] using tr.odd 17 (by decide) 3 (by decide)
  have b4 : A 18 4=10 := by
    simpa only [a4,l174,h175] using tr.odd 17 (by decide) 4 (by decide)
  have b5 : A 18 5=10 := by
    simpa only [a5,l175,h176] using tr.odd 17 (by decide) 5 (by decide)
  have h186 : H 18 6=0 := tr.high_end 18
  have h185 : H 18 5=1 := by
    simpa only [b5,h186] using tr.high 18 5 (by decide)
  have h184 : H 18 4=1 := by
    simpa only [b4,h185] using tr.high 18 4 (by decide)
  have h183 : H 18 3=1 := by
    simpa only [b3,h184] using tr.high 18 3 (by decide)
  have l183 : L 18 3=0 :=
    (tr.low 18 2 (by decide)).trans
      (small_carry_zero _ _ b2.2 (tr.low_bound 18 2))
  have l184 : L 18 4=1 := by
    simpa only [b3,l183] using tr.low 18 3 (by decide)
  have l185 : L 18 5=1 := by
    simpa only [b4,l184] using tr.low 18 4 (by decide)
  have c3 : 10≤A 19 3 ∧ A 19 3≤12 := by
    rw [tr.even 18 (by decide) 3 (by decide) (by decide)]
    simpa only [b3,l183,h183,Nat.add_zero] using
      even_six_to_eight (A 18 2) b2.1 b2.2
  have c4 : A 19 4=5 := by
    simpa only [b4,l184,b3,h184] using
      tr.even 18 (by decide) 4 (by decide) (by decide)
  have c5 : A 19 5=2 := by
    simpa only [b5,l185,b4,h185] using
      tr.even 18 (by decide) 5 (by decide) (by decide)
  have h196 : H 19 6=0 := tr.high_end 19
  have h195 : H 19 5=0 := by
    simpa only [c5,h196] using tr.high 19 5 (by decide)
  have l194 : L 19 4=1 :=
    (tr.low 19 3 (by decide)).trans
      (middle_carry_one _ _ c3.1 (Nat.le_trans c3.2 (by decide))
        (tr.low_bound 19 3))
  have l195 : L 19 5=0 := by
    simpa only [c4,l194] using tr.low 19 4 (by decide)
  have d4 : A 20 4=11 := by
    simpa only [c4,l194,h195] using tr.odd 19 (by decide) 4 (by decide)
  have d5 : A 20 5=4 := by
    simpa only [c5,l195,h196] using tr.odd 19 (by decide) 5 (by decide)
  have h206 : H 20 6=1 := tr.high_end 20
  have h205 : H 20 5=0 := by
    simpa only [d5,h206] using tr.high 20 5 (by decide)
  have l205 : L 20 5=1 :=
    (tr.low 20 4 (by decide)).trans
      (middle_carry_one _ _ (by rw [d4]; decide) (by rw [d4]; decide)
        (tr.low_bound 20 4))
  have last : A 21 5=6 := by
    simpa only [d5,l205,d4,h205] using
      tr.even 20 (by decide) 5 (by decide) (by decide)
  have allowed : A 21 5=0 ∨ A 21 5=2 ∨ A 21 5=5 ∨ A 21 5=7 := by
    rcases tail_terminal_classification A L H tr with hh | hh | hh | hh
    · exact Or.inl hh.1
    · exact Or.inr (Or.inl hh.1)
    · exact Or.inr (Or.inr (Or.inl hh.1))
    · exact Or.inr (Or.inr (Or.inr hh.1))
  exact six_not_allowed _ allowed last

private theorem ten_plus_bit_bounds (p : Nat) (hp : p≤1) :
    10≤10+p ∧ 10+p≤18 := by
  omega

private theorem early_arithmetic
    (x l p r n k b v t m a : Nat)
    (hx : x=8 ∨ x=9) (hl : l≤1) (hn : n≤1) (ht : t≤1)
    (hp : p=(x+l)/10)
    (hr : r=(x+l)%10+(x+1)%10)
    (hk : k=(r+n)/10)
    (hb : b=(10+p+k)%10+(r+1)%10)
    (hv : v=8+p) (hm : m=(b+t)/10)
    (ha : a=(v+m)%10+(v+1)%10) :
    (v+m)/10=0 ∧ (a=17 ∨ a=18 ∨ a=9) ∧
    (x=8 → a=17 ∨ a=18) ∧
    (x=8 → l=0 → t=0 → a=17) ∧
    (x=9 → l=0 → a=17) := by
  have lc := bit_cases l hl
  have nc := bit_cases n hn
  have tc := bit_cases t ht
  rcases hx with rfl | rfl <;> rcases lc with rfl | rfl <;> rcases nc with rfl | rfl <;> rcases tc with rfl | rfl <;> simp_all

private theorem fifteen_offset (p : Nat) (hp : p≤1) :
    (15+p)%10+15%10=10+p := by
  omega

private theorem eight_offset (p : Nat) (hp : p≤1) :
    (7+1)%10+(10+p)%10=8+p := by
  omega

private theorem front_profile_arithmetic
    (x l t a f z g : Nat)
    (hx : x=8 ∨ x=9) (hl : l≤1) (ht : t≤1)
    (hf : f≤1) (hg : g≤1)
    (ha : a=17 ∨ a=18 ∨ a=9)
    (h8 : x=8 → a=17 ∨ a=18)
    (h800 : x=8 → l=0 → t=0 → a=17)
    (h90 : x=9 → l=0 → a=17)
    (hz : z=(5+(a+f)/10)%10+a%10)
    (hn13 : z≠13) (h14 : z=14 → g=1) :
    C12LateCarryProfile x l a t z g := by
  unfold C12LateCarryProfile
  omega

private theorem trace_phase_thirteen_late_profile
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h0 : A 13 0=8 ∨ A 13 0=9)
    (h1 : A 13 1=15) (h2 : A 13 2=3)
    (h3 : A 13 3=7) (h4 : A 13 4=7) (h5 : A 13 5=5) :
    C12LateCarryProfile (A 13 0) (L 13 0) (A 16 1)
      (L 15 1) (A 17 2) (L 17 2) := by
  have h136 : H 13 6=0 := tr.high_end 13
  have h135 : H 13 5=0 := by
    simpa only [h5,h136] using tr.high 13 5 (by decide)
  have h134 : H 13 4=0 := by
    simpa only [h4,h135] using tr.high 13 4 (by decide)
  have h133 : H 13 3=0 := by
    simpa only [h3,h134] using tr.high 13 3 (by decide)
  have h132 : H 13 2=0 := by
    simpa only [h2,h133] using tr.high 13 2 (by decide)
  have h131 : H 13 1=1 := by
    simpa only [h1,h132] using tr.high 13 1 (by decide)
  have l132 : L 13 2=1 :=
    (tr.low 13 1 (by decide)).trans
      (by
        rw [h1]
        exact middle_carry_one 15 _ (by decide) (by decide)
          (tr.low_bound 13 1))
  have l133 : L 13 3=0 := by
    simpa only [h2,l132] using tr.low 13 2 (by decide)
  have l134 : L 13 4=0 := by
    simpa only [h3,l133] using tr.low 13 3 (by decide)
  have l135 : L 13 5=0 := by
    simpa only [h4,l134] using tr.low 13 4 (by decide)
  have b0 : A 14 0=(A 13 0+L 13 0)%10+(A 13 0+1)%10 := by
    simpa only [h131] using tr.odd 13 (by decide) 0 (by decide)
  have b1 : A 14 1=10+L 13 1 := by
    have hh := tr.odd 13 (by decide) 1 (by decide)
    rw [h1,h132,Nat.add_zero] at hh
    exact hh.trans (fifteen_offset _ (tr.low_bound 13 1))
  have b2 : A 14 2=7 := by
    simpa only [h2,l132,h133] using tr.odd 13 (by decide) 2 (by decide)
  have b3 : A 14 3=14 := by
    simpa only [h3,l133,h134] using tr.odd 13 (by decide) 3 (by decide)
  have b4 : A 14 4=14 := by
    simpa only [h4,l134,h135] using tr.odd 13 (by decide) 4 (by decide)
  have b5 : A 14 5=10 := by
    simpa only [h5,l135,h136] using tr.odd 13 (by decide) 5 (by decide)
  have h146 : H 14 6=0 := tr.high_end 14
  have h145 : H 14 5=1 := by
    simpa only [b5,h146] using tr.high 14 5 (by decide)
  have h144 : H 14 4=1 := by
    simpa only [b4,h145] using tr.high 14 4 (by decide)
  have h143 : H 14 3=1 := by
    simpa only [b3,h144] using tr.high 14 3 (by decide)
  have h142 : H 14 2=0 := by
    simpa only [b2,h143] using tr.high 14 2 (by decide)
  have b1range : 10≤A 14 1 ∧ A 14 1≤18 := by
    simpa only [b1] using ten_plus_bit_bounds _ (tr.low_bound 13 1)
  have h141 : H 14 1=1 :=
    (tr.high 14 1 (by decide)).trans
      (middle_carry_one _ _ b1range.1 b1range.2 (by rw [h142]; decide))
  have l142 : L 14 2=1 :=
    (tr.low 14 1 (by decide)).trans
      (middle_carry_one _ _ b1range.1 b1range.2 (tr.low_bound 14 1))
  have l143 : L 14 3=0 := by
    simpa only [b2,l142] using tr.low 14 2 (by decide)
  have l144 : L 14 4=1 := by
    simpa only [b3,l143] using tr.low 14 3 (by decide)
  have l145 : L 14 5=1 := by
    simpa only [b4,l144] using tr.low 14 4 (by decide)
  have c1 : A 15 1=(10+L 13 1+L 14 1)%10+(A 14 0+1)%10 := by
    simpa only [b1,h141] using
      tr.even 14 (by decide) 1 (by decide) (by decide)
  have c2 : A 15 2=8+L 13 1 := by
    have hh := tr.even 14 (by decide) 2 (by decide) (by decide)
    rw [b2,l142,b1,h142,Nat.add_zero] at hh
    exact hh.trans (eight_offset _ (tr.low_bound 13 1))
  have c3 : A 15 3=12 := by
    simpa only [b3,l143,b2,h143] using
      tr.even 14 (by decide) 3 (by decide) (by decide)
  have c4 : A 15 4=10 := by
    simpa only [b4,l144,b3,h144] using
      tr.even 14 (by decide) 4 (by decide) (by decide)
  have c5 : A 15 5=6 := by
    simpa only [b5,l145,b4,h145] using
      tr.even 14 (by decide) 5 (by decide) (by decide)
  have h156 : H 15 6=0 := tr.high_end 15
  have h155 : H 15 5=0 := by
    simpa only [c5,h156] using tr.high 15 5 (by decide)
  have h154 : H 15 4=1 := by
    simpa only [c4,h155] using tr.high 15 4 (by decide)
  have h153 : H 15 3=1 := by
    simpa only [c3,h154] using tr.high 15 3 (by decide)
  have d1 : A 16 1=(A 15 2+L 15 2)%10+(A 15 2+1)%10 := by
    simpa only [h153] using tr.crop15 1 (by decide)
  have early := early_arithmetic
    (A 13 0) (L 13 0) (L 13 1) (A 14 0) (L 14 0) (L 14 1)
    (A 15 1) (A 15 2) (L 15 1) (L 15 2) (A 16 1)
    h0 (tr.low_bound 13 0) (tr.low_bound 14 0) (tr.low_bound 15 1)
    (tr.low 13 0 (by decide)) b0 (tr.low 14 0 (by decide)) c1 c2
    (tr.low 15 1 (by decide)) d1
  have l153 : L 15 3=0 := (tr.low 15 2 (by decide)).trans early.1
  have l154 : L 15 4=1 := by
    simpa only [c3,l153] using tr.low 15 3 (by decide)
  have l155 : L 15 5=1 := by
    simpa only [c4,l154] using tr.low 15 4 (by decide)
  have l156 : L 15 6=0 := by
    simpa only [c5,l155] using tr.low 15 5 (by decide)
  have d2 : A 16 2=5 := by
    simpa only [c3,l153,h154] using tr.crop15 2 (by decide)
  have d3 : A 16 3=1 := by
    simpa only [c4,l154,h155] using tr.crop15 3 (by decide)
  have d4 : A 16 4=13 := by
    simpa only [c5,l155,h156] using tr.crop15 4 (by decide)
  have d5 : A 16 5=10 := by
    simpa only [l156] using tr.pad15
  have h166 : H 16 6=1 := tr.high_end 16
  have h165 : H 16 5=1 := by
    simpa only [d5,h166] using tr.high 16 5 (by decide)
  have h164 : H 16 4=1 := by
    simpa only [d4,h165] using tr.high 16 4 (by decide)
  have h163 : H 16 3=0 := by
    simpa only [d3,h164] using tr.high 16 3 (by decide)
  have h162 : H 16 2=0 := by
    simpa only [d2,h163] using tr.high 16 2 (by decide)
  have l163 : L 16 3=0 :=
    (tr.low 16 2 (by decide)).trans
      (by rw [d2]; exact small_carry_zero 5 _ (by decide) (tr.low_bound 16 2))
  have l164 : L 16 4=0 := by
    simpa only [d3,l163] using tr.low 16 3 (by decide)
  have l165 : L 16 5=1 := by
    simpa only [d4,l164] using tr.low 16 4 (by decide)
  have e2 : A 17 2=(5+(A 16 1+L 16 1)/10)%10+(A 16 1)%10 := by
    simpa only [d2,tr.low 16 1 (by decide),h162,Nat.add_zero] using
      tr.even 16 (by decide) 2 (by decide) (by decide)
  have e3 : A 17 3=6 := by
    simpa only [d3,l163,d2,h163] using
      tr.even 16 (by decide) 3 (by decide) (by decide)
  have e4 : A 17 4=5 := by
    simpa only [d4,l164,d3,h164] using
      tr.even 16 (by decide) 4 (by decide) (by decide)
  have e5 : A 17 5=5 := by
    simpa only [d5,l165,d4,h165] using
      tr.even 16 (by decide) 5 (by decide) (by decide)
  have not13 : A 17 2≠13 := by
    intro hn
    exact trace_forbidden_seventeen A L H tr e3 e4 e5 (Or.inl hn)
  have at14 : A 17 2=14 → L 17 2=1 := by
    intro hn
    rcases bit_cases _ (tr.low_bound 17 2) with hz | ho
    · exact False.elim
        (trace_forbidden_seventeen A L H tr e3 e4 e5 (Or.inr ⟨hn,hz⟩))
    · exact ho
  exact front_profile_arithmetic
    (A 13 0) (L 13 0) (L 15 1) (A 16 1) (L 16 1) (A 17 2) (L 17 2)
    h0 (tr.low_bound 13 0) (tr.low_bound 15 1) (tr.low_bound 16 1)
    (tr.low_bound 17 2) early.2.1 early.2.2.1 early.2.2.2.1
    early.2.2.2.2 e2 not13 at14

/-- Actual-row inlet restrictions for the two remaining phase13 values. -/
theorem returning_phase_thirteen_twelve_eight_nine_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h0 : EightBulkLateTerminalBoundary.capCell k R 13 6=8 ∨ EightBulkLateTerminalBoundary.capCell k R 13 6=9)
    (h1 : EightBulkLateTerminalBoundary.capCell k R 13 5=15) (h2 : EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : EightBulkLateTerminalBoundary.capCell k R 13 3=7) (h4 : EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : EightBulkLateTerminalBoundary.capCell k R 13 1=5) :
    C12LateCarryProfile (EightBulkLateTerminalBoundary.capCell k R 13 6) (tailLow k R 13 0)
      (EightBulkLateTerminalBoundary.capCell k R 16 5) (tailLow k R 15 1)
      (EightBulkLateTerminalBoundary.capCell k R 17 4) (tailLow k R 17 2) := by
  have cap (u i : Nat) (hi : i≤5) :=
    actual_tail_cap k R hw u i hi
  have start0 : tailCell k R 13 0=8 ∨ tailCell k R 13 0=9 := by
    simpa only [cap 13 0 (by decide)] using h0
  have out := trace_phase_thirteen_late_profile
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw)
    start0
    ((cap 13 1 (by decide)).trans h1) ((cap 13 2 (by decide)).trans h2)
    ((cap 13 3 (by decide)).trans h3) ((cap 13 4 (by decide)).trans h4)
    ((cap 13 5 (by decide)).trans h5)
  simpa only [cap 13 0 (by decide),cap 16 1 (by decide),cap 17 2 (by decide)]
    using out

private theorem eleven_low (c : Nat) (hc : c≤1) : (11+c)/10=1 := by
  omega

private theorem eleven_next (c B : Nat) (hc : c≤1)
    (hB : B=(11+c)%10+(11+1)%10) : B=3+c := by
  omega

private theorem five_low_zero (c : Nat) (hc : c≤1) : (5+c)/10=0 := by
  omega

private theorem first_thirteen_eleven (c B b l x : Nat)
    (hc : c≤1) (hb : b≤1) (hB : B=3+c)
    (hl : l=(B+b)/10) (hx : x=(5+l)%10+B%10) : x=8+c := by
  omega

private theorem trace_eleven_to_thirteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (c B b : Nat) (cb : c≤1) (bb : b≤1)
    (start : A 11 0=12 ∧ A 11 1=9 ∧ A 11 2=6 ∧
      A 11 3=6 ∧ A 11 4=2 ∧ A 11 5=5)
    (left_low11 : L 11 0=(11+c)/10)
    (left_step11 : B=(11+c)%10+(11+H 11 0)%10)
    (left_low12 : L 12 0=(B+b)/10)
    (first_step12 : A 13 0=(A 12 0+L 12 0)%10+(B+H 12 0)%10) :
    A 13 0=8+c ∧ A 13 1=15 ∧ A 13 2=3 ∧
      A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5 := by
  rcases start with ⟨a0,a1,a2,a3,a4,a5⟩
  have h116 : H 11 6=0 := tr.high_end 11
  have h115 : H 11 5=0 := by
    simpa only [a5,h116] using tr.high 11 5 (by decide)
  have h114 : H 11 4=0 := by
    simpa only [a4,h115] using tr.high 11 4 (by decide)
  have h113 : H 11 3=0 := by
    simpa only [a3,h114] using tr.high 11 3 (by decide)
  have h112 : H 11 2=0 := by
    simpa only [a2,h113] using tr.high 11 2 (by decide)
  have h111 : H 11 1=0 := by
    simpa only [a1,h112] using tr.high 11 1 (by decide)
  have h110 : H 11 0=1 := by
    simpa only [a0,h111] using tr.high 11 0 (by decide)
  have l110 : L 11 0=1 := left_low11.trans (eleven_low c cb)
  have l111 : L 11 1=1 := by
    simpa only [a0,l110] using tr.low 11 0 (by decide)
  have l112 : L 11 2=1 := by
    simpa only [a1,l111] using tr.low 11 1 (by decide)
  have l113 : L 11 3=0 := by
    simpa only [a2,l112] using tr.low 11 2 (by decide)
  have l114 : L 11 4=0 := by
    simpa only [a3,l113] using tr.low 11 3 (by decide)
  have l115 : L 11 5=0 := by
    simpa only [a4,l114] using tr.low 11 4 (by decide)
  have b0 : A 12 0=5 := by
    simpa only [a0,l110,h111] using tr.odd 11 (by decide) 0 (by decide)
  have b1 : A 12 1=9 := by
    simpa only [a1,l111,h112] using tr.odd 11 (by decide) 1 (by decide)
  have b2 : A 12 2=13 := by
    simpa only [a2,l112,h113] using tr.odd 11 (by decide) 2 (by decide)
  have b3 : A 12 3=12 := by
    simpa only [a3,l113,h114] using tr.odd 11 (by decide) 3 (by decide)
  have b4 : A 12 4=4 := by
    simpa only [a4,l114,h115] using tr.odd 11 (by decide) 4 (by decide)
  have b5 : A 12 5=10 := by
    simpa only [a5,l115,h116] using tr.odd 11 (by decide) 5 (by decide)
  have hB : B=3+c :=
    eleven_next c B cb (by simpa only [h110] using left_step11)
  have h126 : H 12 6=1 := tr.high_end 12
  have h125 : H 12 5=1 := by
    simpa only [b5,h126] using tr.high 12 5 (by decide)
  have h124 : H 12 4=0 := by
    simpa only [b4,h125] using tr.high 12 4 (by decide)
  have h123 : H 12 3=1 := by
    simpa only [b3,h124] using tr.high 12 3 (by decide)
  have h122 : H 12 2=1 := by
    simpa only [b2,h123] using tr.high 12 2 (by decide)
  have h121 : H 12 1=1 := by
    simpa only [b1,h122] using tr.high 12 1 (by decide)
  have h120 : H 12 0=0 := by
    simpa only [b0,h121] using tr.high 12 0 (by decide)
  have l121 : L 12 1=0 := by
    have hl := tr.low 12 0 (by decide)
    rw [b0] at hl
    exact hl.trans (five_low_zero (L 12 0) (tr.low_bound 12 0))
  have l122 : L 12 2=0 := by
    simpa only [b1,l121] using tr.low 12 1 (by decide)
  have l123 : L 12 3=1 := by
    simpa only [b2,l122] using tr.low 12 2 (by decide)
  have l124 : L 12 4=1 := by
    simpa only [b3,l123] using tr.low 12 3 (by decide)
  have l125 : L 12 5=0 := by
    simpa only [b4,l124] using tr.low 12 4 (by decide)
  have out0 : A 13 0=8+c :=
    first_thirteen_eleven c B b (L 12 0) (A 13 0) cb bb hB left_low12
      (by simpa only [b0,h120,Nat.add_zero] using first_step12)
  have out1 : A 13 1=15 := by
    simpa only [b1,l121,b0,h121] using tr.even 12 (by decide) 1 (by decide) (by decide)
  have out2 : A 13 2=3 := by
    simpa only [b2,l122,b1,h122] using tr.even 12 (by decide) 2 (by decide) (by decide)
  have out3 : A 13 3=7 := by
    simpa only [b3,l123,b2,h123] using tr.even 12 (by decide) 3 (by decide) (by decide)
  have out4 : A 13 4=7 := by
    simpa only [b4,l124,b3,h124] using tr.even 12 (by decide) 4 (by decide) (by decide)
  have out5 : A 13 5=5 := by
    simpa only [b5,l125,b4,h125] using tr.even 12 (by decide) 5 (by decide) (by decide)
  exact ⟨out0,out1,out2,out3,out4,out5⟩

private theorem actual_left_cap
    (k : Nat) (R : Nat → List Nat) (hw : 7≤(R 0).length) (u : Nat) :
    cell (fullRow k R u) (1+(R 0).length)=EightBulkLateTerminalBoundary.capCell k R u 7 := by
  have hb : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 1+(R 0).length=(word u).length+((R 0).length-7) := by
    rw [hb]
    omega
  change (word u++periodicRow (304*k) R u).getD (1+(R 0).length) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-7) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-7)

/-- The actual seventh-eleven C12 branch supplies X=8+c, and therefore
inherits a new later carry requirement without an added prefix premise. -/
theorem returning_phase_eleven_twelve_seventh_eleven_late_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (h7 : EightBulkLateTerminalBoundary.capCell k R 11 7=11)
    (a0 : EightBulkLateTerminalBoundary.capCell k R 11 6=12) (a1 : EightBulkLateTerminalBoundary.capCell k R 11 5=9)
    (a2 : EightBulkLateTerminalBoundary.capCell k R 11 4=6) (a3 : EightBulkLateTerminalBoundary.capCell k R 11 3=6)
    (a4 : EightBulkLateTerminalBoundary.capCell k R 11 2=2) (a5 : EightBulkLateTerminalBoundary.capCell k R 11 1=5) :
    EightBulkLateTerminalBoundary.capCell k R 13 6=
      8+lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (1+(R 0).length) ∧
    C12LateCarryProfile (EightBulkLateTerminalBoundary.capCell k R 13 6) (tailLow k R 13 0)
      (EightBulkLateTerminalBoundary.capCell k R 16 5) (tailLow k R 15 1)
      (EightBulkLateTerminalBoundary.capCell k R 17 4) (tailLow k R 17 2) := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  let z := cell (Q 11) j
  let c := lowAt (Q 11) (rightFrameAt 11).lowIn j
  let B := cell (Q 12) j
  let b := lowAt (Q 12) (rightFrameAt 12).lowIn j
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=8+(R 0).length := by
    have hb := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb,hr]
  have hj : j+1=2+(R 0).length := by dsimp only [j]; omega
  have hprev : 2+(R 0).length-1=j := by dsimp only [j]; omega
  have hpos : 0<j := by dsimp only [j]; omega
  have hin (u : Nat) : j<(Q u).length := by rw [hlen]; dsimp only [j]; omega
  have hfirstin (u : Nat) : 2+(R 0).length<(Q u).length := by rw [hlen]; omega
  have hz : z=11 := by
    simpa only [z,Q,j,actual_left_cap k R hw 11] using h7
  have hc : c≤1 :=
    existingPhaseElevenLowBound (Q 11) (hedge 11).1 (rightFrameAt 11).lowIn
      j (low_in_le 11)
  have hb : b≤1 :=
    existingPhaseElevenLowBound (Q 12) (hedge 12).1 (rightFrameAt 12).lowIn
      j (low_in_le 12)
  have hlow11 : tailLow k R 11 0=(11+c)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 11) (rightFrameAt 11).lowIn j (hin 11)
    change lowAt (Q 11) (rightFrameAt 11).lowIn (j+1)=(z+c)/10 at hs
    simpa only [tailLow,Q,Nat.add_zero,hj,hz] using hs
  have hlow12 : tailLow k R 12 0=(B+b)/10 := by
    have hs := existingPhaseElevenLowSucc (Q 12) (rightFrameAt 12).lowIn j (hin 12)
    simpa only [tailLow,Q,Nat.add_zero,hj,B,b] using hs
  have hstep11 : B=(11+c)%10+(11+tailHigh k R 11 0)%10 := by
    have crop : (rightFrameAt 11).targetLeft.length=0 := rfl
    have parity : ¬11%2=0 := by decide
    have hs := right_cap_interior_step 11 j (Q 11) (Q 12) (hedge 11)
      hpos (hin 11) (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hin 12)
    have hs' : B=(z+c)%10+(z+tailHigh k R 11 0)%10 := by
      simpa only [B,z,c,tailHigh,Q,cell,crop,Nat.sub_zero,parity,ite_false,
        Nat.add_zero,hj] using hs
    simpa only [hz] using hs'
  have hstep12 : tailCell k R 13 0=
      (tailCell k R 12 0+tailLow k R 12 0)%10+(B+tailHigh k R 12 0)%10 := by
    have crop : (rightFrameAt 12).targetLeft.length=0 := rfl
    have parity : 12%2=0 := by decide
    have hs := right_cap_interior_step 12 (2+(R 0).length) (Q 12) (Q 13)
      (hedge 12) (by omega) (hfirstin 12)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero]; exact hfirstin 13)
    simpa only [B,tailCell,tailLow,tailHigh,Q,cell,crop,Nat.sub_zero,
      parity,ite_true,Nat.add_zero,hprev] using hs
  have start : tailCell k R 11 0=12 ∧ tailCell k R 11 1=9 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=6 ∧
      tailCell k R 11 4=2 ∧ tailCell k R 11 5=5 :=
    ⟨(actual_tail_cap k R hw6 11 0 (by decide)).trans a0,
     (actual_tail_cap k R hw6 11 1 (by decide)).trans a1,
     (actual_tail_cap k R hw6 11 2 (by decide)).trans a2,
     (actual_tail_cap k R hw6 11 3 (by decide)).trans a3,
     (actual_tail_cap k R hw6 11 4 (by decide)).trans a4,
     (actual_tail_cap k R hw6 11 5 (by decide)).trans a5⟩
  have out := trace_eleven_to_thirteen
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw6)
    c B b hc hb start hlow11 hstep11 hlow12 hstep12
  rcases out with ⟨out0,out1,out2,out3,out4,out5⟩
  have selected : tailCell k R 13 0=8 ∨ tailCell k R 13 0=9 := by
    rcases bit_cases c hc with hz0 | ho
    · exact Or.inl (by simpa only [hz0] using out0)
    · exact Or.inr (by simpa only [ho] using out0)
  have late := trace_phase_thirteen_late_profile
    (tailCell k R) (tailLow k R) (tailHigh k R) (actual_tail_trace k R hk h hw6)
    selected out1 out2 out3 out4 out5
  constructor
  · simpa only [c,Q,j,actual_tail_cap k R hw6 13 0 (by decide)] using out0
  · simpa only [actual_tail_cap k R hw6 13 0 (by decide),
      actual_tail_cap k R hw6 16 1 (by decide),
      actual_tail_cap k R hw6 17 2 (by decide)] using late

#print axioms returning_phase_thirteen_twelve_eight_nine_late_profile
#print axioms returning_phase_eleven_twelve_seventh_eleven_late_profile

end NeutralNineCap.EightBulkTwelveCornerLateCarryRefinement
