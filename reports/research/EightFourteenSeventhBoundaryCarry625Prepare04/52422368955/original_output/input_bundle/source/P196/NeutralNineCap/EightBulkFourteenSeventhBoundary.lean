import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile

/-! A length-independent restriction on the SAME positive 304*k return.
Under the actual phase-nine tail [6,10,10,6], fifth-last ten, sixth-last
fourteen, and its correlated phase-nine/ten low inlets zero/one, the
seventh-last cell is four or nine. The exact crop15 and later exit21
are used on the same complete rows. SOURCE ONLY, UNCOMPILED.
No suffix occurrence, return realization, or runtime input union is asserted. -/
namespace NeutralNineCap.EightBulkFourteenSeventhBoundary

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

macro "existingFourteenSeventeenFiber" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement
    `NeutralNineCap.EightBulkPhaseNineCarryRefinement.phase_seventeen_penult_twenty_fiber))

private structure TailTrace (A L H : Nat → Nat → Nat) : Prop where
  coeff_bound : ∀ u i, A u i≤18
  low_bound : ∀ u i, L u i≤1
  low : ∀ u i, i≤4 → L u (i+1)=(A u i+L u i)/10
  high : ∀ u i, i≤4 → H u i=(A u i+H u (i+1))/10
  high_end : ∀ u, H u 5=(rightFrameAt u).highIn
  odd : ∀ u, u=11 ∨ u=13 ∨ u=17 ∨ u=19 → ∀ i, i≤4 →
    A (u+1) i=(A u i+L u i)%10+(A u i+H u (i+1))%10
  even : ∀ u, u=12 ∨ u=14 ∨ u=16 ∨ u=18 ∨ u=20 →
    ∀ i, 1≤i → i≤4 →
    A (u+1) i=(A u i+L u i)%10+(A u (i-1)+H u i)%10
  crop15 : ∀ i, i≤3 →
    A 16 i=(A 15 (i+1)+L 15 (i+1))%10+
      (A 15 (i+1)+H 15 (i+2))%10
  raw16 : A 16 4=10+L 15 5
  term20 : 5=L 20 5+(A 20 4+1)%10
  exit19 : L 19 5=0
  exit21 : L 21 5=0


/- Small arithmetic lemmas isolate every modular constraint from the
   multi-phase trace context. Each Boolean split is kernel checked. -/
private theorem bit_carry_two (e : Nat) (he : e≤1) :
    (2+e)/10=0 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bit_carry_six (e : Nat) (he : e≤1) :
    (6+e)/10=0 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bit_output_thirteen (e : Nat) (he : e≤1) :
    (6+e)%10+6=12+e := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bit_carry_twelve (e f : Nat) (he : e≤1) (hf : f≤1) :
    (12+e+f)/10=1 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;> decide

private theorem bit_output_fourteen (e : Nat) (he : e≤1) :
    5+(12+e+1)%10=8+e := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bit_crop_fifteen (e f : Nat) (he : e≤1) (hf : f≤1) :
    (10+(8+e+f)/10)%10=0 ∨
      ((10+(8+e+f)/10)%10=1 ∧
       (8+e+f)%10+(8+e+1)%10=0) := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;> decide

private theorem bit_carry_one (e : Nat) (he : e≤1) :
    (1+e)/10=0 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bit_output_seventeen (e : Nat) (he : e≤1) :
    (1+e)%10+1=2+e := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bits_carry_two (e f : Nat) (he : e≤1) (hf : f≤1) :
    (2+e+f)/10=0 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;> decide

private theorem bit_output_eighteen (e : Nat) (he : e≤1) :
    (2+e+1)%10=3+e := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem bits_carry_three (e f : Nat) (he : e≤1) (hf : f≤1) :
    (3+e+f)/10=0 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;> decide

private theorem bits_output_nineteen (e f : Nat) (he : e≤1) (hf : f≤1) :
    (3+e+f)%10+(3+e)%10=6+2*e+f := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;> decide

private theorem bits_twenty_one_exit_impossible
    (e f g y z : Nat) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (hy : y=(4+g)%10+(6+2*e+f)%10)
    (hz : 0=(y+z)/10) : False := by
  rcases existingCarry06BitCases e he with rfl | rfl <;>
    rcases existingCarry06BitCases f hf with rfl | rfl <;>
    rcases existingCarry06BitCases g hg with rfl | rfl <;> omega

private theorem bit_carry_ten (e : Nat) (he : e≤1) :
    (10+e)/10=1 := by
  rcases existingCarry06BitCases e he with rfl | rfl <;> decide

private theorem phase_sixteen_tail_scalar
    (x b e f g q h2 h3 h4 y2 y3 y4 : Nat)
    (he : e≤1) (hf : f≤1)
    (hlo1 : f=(x+e)/10) (hlo2 : g=(b+f)/10)
    (hlo3 : q=(13+g)/10)
    (hhi4 : h4=(10+1)/10) (hhi3 : h3=(13+h4)/10)
    (hhi2 : h2=(b+h3)/10)
    (hout2 : y2=(b+f)%10+(x+h2)%10)
    (hout3 : y3=(13+g)%10+(b+h3)%10)
    (hout4 : y4=(10+q)%10+(13+h4)%10)
    (branch : b=0 ∨ (b=1 ∧ x=0)) :
    y4=5 ∧ (y3=4 ∨ (y3=5 ∧ y2=1)) := by
  have h4one : h4=1 := hhi4
  have h3one : h3=1 := by simpa only [h4one] using hhi3
  rcases branch with hb | ⟨hb,hx⟩
  · have gzero : g=0 := by
      rw [hb,Nat.zero_add] at hlo2
      exact hlo2.trans (Nat.div_eq_of_lt
        (Nat.lt_of_le_of_lt hf (by decide : 1<10)))
    have qone : q=1 := by simpa only [gzero] using hlo3
    refine ⟨?_,Or.inl ?_⟩
    · simpa only [qone,h4one] using hout4
    · simpa only [gzero,hb,h3one] using hout3
  · have fzero : f=0 := by
      rw [hx,Nat.zero_add] at hlo1
      exact hlo1.trans (Nat.div_eq_of_lt
        (Nat.lt_of_le_of_lt he (by decide : 1<10)))
    have gzero : g=0 := by simpa only [hb,fzero] using hlo2
    have qone : q=1 := by simpa only [gzero] using hlo3
    have h2zero : h2=0 := by simpa only [hb,h3one] using hhi2
    refine ⟨?_,Or.inr ⟨?_,?_⟩⟩
    · simpa only [qone,h4one] using hout4
    · simpa only [gzero,hb,h3one] using hout3
    · simpa only [hb,fzero,hx,h2zero] using hout2

private theorem zero_inlet_row_seventeen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 11 0=11 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5)
    (hinlet : L 11 0=0) :
    A 17 4=5 ∧ (A 17 3=4 ∨ (A 17 3=5 ∧ A 17 2=1)) := by

  rcases start with ⟨a110,a111,a112,a113,a114⟩
  have h11 : H 11 5=0 := tr.high_end 11
  have h12 : H 12 5=1 := tr.high_end 12
  have h13 : H 13 5=0 := tr.high_end 13
  have h14 : H 14 5=0 := tr.high_end 14
  have h15 : H 15 5=0 := tr.high_end 15
  have h16 : H 16 5=1 := tr.high_end 16
  have hi114 : H 11 4=0 := by
    simpa only [a114,h11] using tr.high 11 4 (by decide)
  have hi113 : H 11 3=0 := by
    simpa only [a113,hi114] using tr.high 11 3 (by decide)
  have hi112 : H 11 2=0 := by
    simpa only [a112,hi113] using tr.high 11 2 (by decide)
  have hi111 : H 11 1=0 := by
    simpa only [a111,hi112] using tr.high 11 1 (by decide)
  have lo111 : L 11 1=1 := by
    simpa only [a110,hinlet] using tr.low 11 0 (by decide)
  have lo112 : L 11 2=0 := by
    simpa only [a111,lo111] using tr.low 11 1 (by decide)
  have lo113 : L 11 3=0 := by
    simpa only [a112,lo112] using tr.low 11 2 (by decide)
  have lo114 : L 11 4=0 := by
    simpa only [a113,lo113] using tr.low 11 3 (by decide)
  have a120 : A 12 0=2 := by
    simpa only [a110,hinlet,hi111] using tr.odd 11 (Or.inl rfl) 0 (by decide)
  have a121 : A 12 1=13 := by
    simpa only [a111,lo111,hi112] using tr.odd 11 (Or.inl rfl) 1 (by decide)
  have a122 : A 12 2=12 := by
    simpa only [a112,lo112,hi113] using tr.odd 11 (Or.inl rfl) 2 (by decide)
  have a123 : A 12 3=4 := by
    simpa only [a113,lo113,hi114] using tr.odd 11 (Or.inl rfl) 3 (by decide)
  have a124 : A 12 4=10 := by
    simpa only [a114,lo114,h11] using tr.odd 11 (Or.inl rfl) 4 (by decide)
  have lo121 : L 12 1=0 := by
    simpa only [a120,bit_carry_two (L 12 0) (tr.low_bound 12 0)] using tr.low 12 0 (by decide)
  have lo122 : L 12 2=1 := by
    simpa only [a121,lo121] using tr.low 12 1 (by decide)
  have lo123 : L 12 3=1 := by
    simpa only [a122,lo122] using tr.low 12 2 (by decide)
  have lo124 : L 12 4=0 := by
    simpa only [a123,lo123] using tr.low 12 3 (by decide)
  have hi124 : H 12 4=1 := by
    simpa only [a124,h12] using tr.high 12 4 (by decide)
  have hi123 : H 12 3=0 := by
    simpa only [a123,hi124] using tr.high 12 3 (by decide)
  have hi122 : H 12 2=1 := by
    simpa only [a122,hi123] using tr.high 12 2 (by decide)
  have hi121 : H 12 1=1 := by
    simpa only [a121,hi122] using tr.high 12 1 (by decide)
  have a131 : A 13 1=6 := by
    simpa only [a121,lo121,a120,hi121] using tr.even 12 (Or.inl rfl) 1 (by decide) (by decide)
  have a132 : A 13 2=7 := by
    simpa only [a122,lo122,a121,hi122] using tr.even 12 (Or.inl rfl) 2 (by decide) (by decide)
  have a133 : A 13 3=7 := by
    simpa only [a123,lo123,a122,hi123] using tr.even 12 (Or.inl rfl) 3 (by decide) (by decide)
  have a134 : A 13 4=5 := by
    simpa only [a124,lo124,a123,hi124] using tr.even 12 (Or.inl rfl) 4 (by decide) (by decide)
  have lo132 : L 13 2=0 := by
    simpa only [a131,bit_carry_six (L 13 1) (tr.low_bound 13 1)] using tr.low 13 1 (by decide)
  have lo133 : L 13 3=0 := by
    simpa only [a132,lo132] using tr.low 13 2 (by decide)
  have lo134 : L 13 4=0 := by
    simpa only [a133,lo133] using tr.low 13 3 (by decide)
  have hi134 : H 13 4=0 := by
    simpa only [a134,h13] using tr.high 13 4 (by decide)
  have hi133 : H 13 3=0 := by
    simpa only [a133,hi134] using tr.high 13 3 (by decide)
  have hi132 : H 13 2=0 := by
    simpa only [a132,hi133] using tr.high 13 2 (by decide)
  have a141 : A 14 1=12+L 13 1 := by
    simpa only [a131,hi132,Nat.add_zero,bit_output_thirteen (L 13 1) (tr.low_bound 13 1)] using tr.odd 13 (Or.inr (Or.inl rfl)) 1 (by decide)
  have a142 : A 14 2=14 := by
    simpa only [a132,lo132,hi133] using tr.odd 13 (Or.inr (Or.inl rfl)) 2 (by decide)
  have a143 : A 14 3=14 := by
    simpa only [a133,lo133,hi134] using tr.odd 13 (Or.inr (Or.inl rfl)) 3 (by decide)
  have a144 : A 14 4=10 := by
    simpa only [a134,lo134,h13] using tr.odd 13 (Or.inr (Or.inl rfl)) 4 (by decide)
  have lo142 : L 14 2=1 := by
    simpa only [a141,bit_carry_twelve (L 13 1) (L 14 1) (tr.low_bound 13 1) (tr.low_bound 14 1)] using tr.low 14 1 (by decide)
  have lo143 : L 14 3=1 := by
    simpa only [a142,lo142] using tr.low 14 2 (by decide)
  have lo144 : L 14 4=1 := by
    simpa only [a143,lo143] using tr.low 14 3 (by decide)
  have hi144 : H 14 4=1 := by
    simpa only [a144,h14] using tr.high 14 4 (by decide)
  have hi143 : H 14 3=1 := by
    simpa only [a143,hi144] using tr.high 14 3 (by decide)
  have hi142 : H 14 2=1 := by
    simpa only [a142,hi143] using tr.high 14 2 (by decide)
  have a152 : A 15 2=8+L 13 1 := by
    simpa only [a142,lo142,a141,hi142,bit_output_fourteen (L 13 1) (tr.low_bound 13 1)] using tr.even 14 (Or.inr (Or.inl rfl)) 2 (by decide) (by decide)
  have a153 : A 15 3=10 := by
    simpa only [a143,lo143,a142,hi143] using tr.even 14 (Or.inr (Or.inl rfl)) 3 (by decide) (by decide)
  have a154 : A 15 4=6 := by
    simpa only [a144,lo144,a143,hi144] using tr.even 14 (Or.inr (Or.inl rfl)) 4 (by decide) (by decide)
  have lo153 : L 15 3=(8+L 13 1+L 15 2)/10 := by
    simpa only [a152] using tr.low 15 2 (by decide)
  have lo154 : L 15 4=1 := by
    simpa only [a153,bit_carry_ten (L 15 3) (tr.low_bound 15 3)] using tr.low 15 3 (by decide)
  have lo155 : L 15 5=0 := by
    simpa only [a154,lo154] using tr.low 15 4 (by decide)
  have hi154 : H 15 4=0 := by
    simpa only [a154,h15] using tr.high 15 4 (by decide)
  have hi153 : H 15 3=1 := by
    simpa only [a153,hi154] using tr.high 15 3 (by decide)
  have a161 : A 16 1=(8+L 13 1+L 15 2)%10+(8+L 13 1+1)%10 := by
    simpa only [a152,hi153] using tr.crop15 1 (by decide)
  have a162 : A 16 2=(10+L 15 3)%10 := by
    simpa only [a153,hi154,Nat.add_zero] using tr.crop15 2 (by decide)
  have a163 : A 16 3=13 := by
    simpa only [a154,lo154,h15] using tr.crop15 3 (by decide)
  have a164 : A 16 4=10 := by
    simpa only [lo155] using tr.raw16
  have branch : A 16 2=0 ∨ (A 16 2=1 ∧ A 16 1=0) := by
    simpa only [a162,a161,lo153] using
      bit_crop_fifteen (L 13 1) (L 15 2) (tr.low_bound 13 1) (tr.low_bound 15 2)
  exact phase_sixteen_tail_scalar
    (A 16 1) (A 16 2) (L 16 1) (L 16 2) (L 16 3) (L 16 4)
    (H 16 2) (H 16 3) (H 16 4) (A 17 2) (A 17 3) (A 17 4)
    (tr.low_bound 16 1) (tr.low_bound 16 2)
    (tr.low 16 1 (by decide)) (tr.low 16 2 (by decide))
    (by simpa only [a163] using tr.low 16 3 (by decide))
    (by simpa only [a164,h16] using tr.high 16 4 (by decide))
    (by simpa only [a163] using tr.high 16 3 (by decide))
    (tr.high 16 2 (by decide))
    (tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide) (by decide))
    (by simpa only [a163] using
      tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide) (by decide))
    (by simpa only [a164,a163] using
      tr.even 16 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide) (by decide))
    branch

private theorem last_three_one_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 17 2=1 ∧ A 17 3=5 ∧ A 17 4=5) : False := by

  rcases start with ⟨a172,a173,a174⟩
  have h17 : H 17 5=0 := tr.high_end 17
  have h18 : H 18 5=0 := tr.high_end 18
  have h19 : H 19 5=0 := tr.high_end 19
  have h20 : H 20 5=1 := tr.high_end 20
  have hi174 : H 17 4=0 := by
    simpa only [a174,h17] using tr.high 17 4 (by decide)
  have hi173 : H 17 3=0 := by
    simpa only [a173,hi174] using tr.high 17 3 (by decide)
  have lo173 : L 17 3=0 := by
    simpa only [a172,bit_carry_one (L 17 2) (tr.low_bound 17 2)] using tr.low 17 2 (by decide)
  have lo174 : L 17 4=0 := by
    simpa only [a173,lo173] using tr.low 17 3 (by decide)
  have a182 : A 18 2=2+L 17 2 := by
    simpa only [a172,hi173,Nat.add_zero,bit_output_seventeen (L 17 2) (tr.low_bound 17 2)] using tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 2 (by decide)
  have a183 : A 18 3=10 := by
    simpa only [a173,lo173,hi174] using tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide)
  have a184 : A 18 4=10 := by
    simpa only [a174,lo174,h17] using tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide)
  have hi184 : H 18 4=1 := by
    simpa only [a184,h18] using tr.high 18 4 (by decide)
  have hi183 : H 18 3=1 := by
    simpa only [a183,hi184] using tr.high 18 3 (by decide)
  have lo183 : L 18 3=0 := by
    simpa only [a182,bits_carry_two (L 17 2) (L 18 2) (tr.low_bound 17 2) (tr.low_bound 18 2)] using tr.low 18 2 (by decide)
  have lo184 : L 18 4=1 := by
    simpa only [a183,lo183] using tr.low 18 3 (by decide)
  have a193 : A 19 3=3+L 17 2 := by
    simpa only [a183,lo183,a182,hi183,Nat.zero_add,bit_output_eighteen (L 17 2) (tr.low_bound 17 2)] using tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 3 (by decide) (by decide)
  have a194 : A 19 4=2 := by
    simpa only [a184,lo184,a183,hi184] using tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide)
  have hi194 : H 19 4=0 := by
    simpa only [a194,h19] using tr.high 19 4 (by decide)
  have lo194 : L 19 4=0 := by
    simpa only [a193,bits_carry_three (L 17 2) (L 19 3) (tr.low_bound 17 2) (tr.low_bound 19 3)] using tr.low 19 3 (by decide)
  have a203 : A 20 3=6+2*L 17 2+L 19 3 := by
    simpa only [a193,hi194,Nat.add_zero,bits_output_nineteen (L 17 2) (L 19 3) (tr.low_bound 17 2) (tr.low_bound 19 3)] using tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 3 (by decide)
  have a204 : A 20 4=4 := by
    simpa only [a194,lo194,h19] using tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide)
  have hi204 : H 20 4=0 := by
    simpa only [a204,h20] using tr.high 20 4 (by decide)
  have a214 : A 21 4=(4+L 20 4)%10+(6+2*L 17 2+L 19 3)%10 := by
    simpa only [a204,a203,hi204,Nat.add_zero] using tr.even 20 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) 4 (by decide) (by decide)
  have exitEq : 0=(A 21 4+L 21 4)/10 :=
    tr.exit21.symm.trans (tr.low 21 4 (by decide))
  exact bits_twenty_one_exit_impossible
    (L 17 2) (L 19 3) (L 20 4) (A 21 4) (L 21 4)
    (tr.low_bound 17 2) (tr.low_bound 19 3) (tr.low_bound 20 4) a214 exitEq

private theorem eleven_inlet_one_scalar
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (start : A 11 0=11 ∧ A 11 1=6 ∧ A 11 2=6 ∧ A 11 3=2 ∧ A 11 4=5) :
    L 11 0=1 := by
  by_cases hz : L 11 0=0
  · have prof := zero_inlet_row_seventeen A L H tr start hz
    have l173 := tr.low_bound 17 3
    have lo173 : L 17 4=(A 17 3+L 17 3)/10 := tr.low 17 3 (by decide)
    have low174 : L 17 4=0 := by rcases prof.2 with p4 | p5 <;> omega
    have lowShift (u i : Nat) (hi : i≤3) :
        L u ((i+1)+1)=(A u (i+1)+L u (i+1))/10 :=
      tr.low u (i+1) (Nat.succ_le_succ hi)
    have highShift (u i : Nat) (hi : i≤3) :
        H u (i+1)=(A u (i+1)+H u ((i+1)+1))/10 :=
      tr.high u (i+1) (Nat.succ_le_succ hi)
    have later := existingFourteenSeventeenFiber
      (fun u i => A u (i+1)) (fun u i => L u (i+1)) (fun u i => H u (i+1))
      (fun u i => tr.coeff_bound u (i+1)) (fun u i => tr.low_bound u (i+1))
      lowShift highShift
      (show H 17 5=0 from tr.high_end 17)
      (show H 18 5=0 from tr.high_end 18)
      (show H 19 5=0 from tr.high_end 19)
      (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 3 (by decide))
      (tr.odd 17 (Or.inr (Or.inr (Or.inl rfl))) 4 (by decide))
      (tr.even 18 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) 4 (by decide) (by decide))
      (tr.odd 19 (Or.inr (Or.inr (Or.inr rfl))) 4 (by decide))
      tr.term20 tr.exit19 (Or.inr ⟨prof.1,low174⟩)
    have allowed : A 17 3=0 ∨ A 17 3=2 ∨ A 17 3=5 ∨ A 17 3=7 :=
      later.2 prof.1
    have selected : A 17 2=1 ∧ A 17 3=5 ∧ A 17 4=5 := by
      rcases prof.2 with p4 | p5 <;> omega
    exact False.elim (last_three_one_impossible A L H tr selected)
  · have hb := tr.low_bound 11 0
    omega


private def tailCell (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) ((3+(R 0).length)+i)

private def tailLow (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn ((3+(R 0).length)+i)

private def tailHigh (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn ((3+(R 0).length)+i)

private theorem actual_tail_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length) :
    TailTrace (tailCell k R) (tailLow k R) (tailHigh k R) := by
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  change TailTrace A L H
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
    have hj : j+(i+1)-1=j+i := by
      simp only [←Nat.add_assoc,Nat.add_sub_cancel]
    have hs := right_cap_interior_step 15 (j+(i+1)) (Q 15) (Q 16)
      (hedge 15) (existingCarry06AnchorPositive 3 (R 0).length (i+1) (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 4 (i+1) (Nat.succ_le_succ hi))
      (by rw [crop]; exact existingCarry06AnchorPositive 3 (R 0).length (i+1) (by decide))
      (by rw [crop,hj,hlen] <;> exact existingCarry06TailLt j 4 i (Nat.le_trans hi (by decide : 3≤4)))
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
      (by rw [existingPhaseElevenWidth k R hk h 20]; exact Nat.lt_of_lt_of_le (by decide : 0<5) hw) (hedge 20)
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
  exact ⟨hA,hL,hlow,hhigh,hhighEnd,hodd,heven,crop15,raw16,term20,exit19,exit21⟩

private theorem tail_cap
    (k : Nat) (R : Nat → List Nat) (hw : 5≤(R 0).length)
    (u i : Nat) (hi : i≤4) :
    tailCell k R u i=capCell k R u (5-i) := by
  have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : (3+(R 0).length)+i=(word u).length+((R 0).length-(5-i)) := by
    rw [hb0]
    exact existingCarry06CapIndex 3 (R 0).length 5 i (by decide) hw
      (Nat.le_trans hi (by decide : 4≤5))
  change (word u++periodicRow (304*k) R u).getD ((3+(R 0).length)+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(5-i))

private theorem actual_eleven_inlet_one
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (hy : capCell k R 11 5=11)
    (ha : capCell k R 11 4=6) (hb : capCell k R 11 3=6)
    (hc : capCell k R 11 2=2) (hd : capCell k R 11 1=5) :
    fifthLastLowAtEleven k R=1 := by
  have start : tailCell k R 11 0=11 ∧ tailCell k R 11 1=6 ∧
      tailCell k R 11 2=6 ∧ tailCell k R 11 3=2 ∧ tailCell k R 11 4=5 :=
    ⟨(tail_cap k R hw 11 0 (by decide)).trans hy,
     (tail_cap k R hw 11 1 (by decide)).trans ha,
     (tail_cap k R hw 11 2 (by decide)).trans hb,
     (tail_cap k R hw 11 3 (by decide)).trans hc,
     (tail_cap k R hw 11 4 (by decide)).trans hd⟩
  have hh := eleven_inlet_one_scalar (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw) start
  simpa only [tailLow,fifthLastLowAtEleven,Nat.add_zero] using hh

private def earlyCell (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  cell (fullRow k R u) (1+(R 0).length+i)

private def earlyLow (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  lowAt (fullRow k R u) (rightFrameAt u).lowIn (1+(R 0).length+i)

private def earlyHigh (k : Nat) (R : Nat → List Nat) (u i : Nat) : Nat :=
  highAt (fullRow k R u) (rightFrameAt u).highIn (1+(R 0).length+i)

private structure EarlyTrace (A L H : Nat → Nat → Nat) : Prop where
  coeff_bound : ∀ u i, A u i≤18
  low_bound : ∀ u i, L u i≤1
  low : ∀ u i, i≤6 → L u (i+1)=(A u i+L u i)/10
  high : ∀ u i, i≤6 → H u i=(A u i+H u (i+1))/10
  high_end : ∀ u, H u 7=(rightFrameAt u).highIn
  odd9 : ∀ i, i≤6 →
    A 10 i=(A 9 i+L 9 i)%10+(A 9 i+H 9 (i+1))%10
  even10 : ∀ i, 1≤i → i≤6 →
    A 11 i=(A 10 i+L 10 i)%10+(A 10 (i-1)+H 10 i)%10

private theorem actual_early_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    EarlyTrace (earlyCell k R) (earlyLow k R) (earlyHigh k R) := by
  let Q := fun u => fullRow k R u
  let j := 1+(R 0).length
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+7 := by
    have hb0 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simpa only [Q,fullRow,List.length_append,hb0,hr,j] using
      (existingCarry06AnchorLength 1 (R 0).length 7 (by decide))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro u i
    exact existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  · intro u i
    exact existingPhaseElevenLowBound (Q u) (hedge u).1
      (rightFrameAt u).lowIn (j+i) (low_in_le u)
  · intro u i hi
    have hh := existingPhaseElevenLowSucc (Q u) (rightFrameAt u).lowIn
      (j+i) (by rw [hlen] <;> exact existingCarry06TailLt j 6 i hi)
    simpa only [earlyCell,earlyLow,Q,j,Nat.add_assoc] using hh
  · intro u i hi
    have hh := existingPhaseElevenHighSucc (Q u) (rightFrameAt u).highIn
      (j+i) (by rw [hlen] <;> exact existingCarry06TailLt j 6 i hi)
    simpa only [earlyCell,earlyHigh,Q,j,Nat.add_assoc] using hh
  · intro u
    change exitCarry ((Q u).drop (j+7)).reverse (rightFrameAt u).highIn=_
    rw [←hlen u,List.drop_length] <;> rfl
  · intro i hi
    have hcrop : (rightFrameAt 9).targetLeft.length=0 := rfl
    have hparity : ¬9%2=0 := by decide
    have hh := right_cap_interior_step 9 (j+i) (Q 9) (Q 10)
      (hedge 9) (existingCarry06AnchorPositive 1 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 6 i hi)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 6 i hi)
    simpa only [earlyCell,earlyLow,earlyHigh,Q,j,cell,hcrop,
      Nat.sub_zero,hparity,ite_false,Nat.add_assoc] using hh
  · intro i hi hi6
    have hcrop : (rightFrameAt 10).targetLeft.length=0 := rfl
    have hparity : 10%2=0 := by decide
    have hj : 1+(R 0).length+i-1=1+(R 0).length+(i-1) :=
      existingCarry06PredecessorIndex (1+(R 0).length) i hi
    have hh := right_cap_interior_step 10 (j+i) (Q 10) (Q 11)
      (hedge 10) (existingCarry06AnchorPositive 1 (R 0).length i (by decide))
      (by rw [hlen] <;> exact existingCarry06TailLt j 6 i hi6)
      (by rw [hcrop] <;> exact Nat.zero_le _)
      (by rw [hcrop,Nat.sub_zero,hlen] <;> exact existingCarry06TailLt j 6 i hi6)
    simpa only [earlyCell,earlyLow,earlyHigh,Q,j,cell,hcrop,
      Nat.sub_zero,hparity,ite_true,hj] using hh

private theorem early_cap
    (k : Nat) (R : Nat → List Nat) (hw : 7≤(R 0).length)
    (u i : Nat) (hi : i≤6) :
    earlyCell k R u i=capCell k R u (7-i) := by
  have hb0 : (word u).length=8 := (existingPhaseElevenPorts u).1
  have hj : 1+(R 0).length+i=(word u).length+((R 0).length-(7-i)) := by
    rw [hb0]
    exact existingCarry06CapIndex 1 (R 0).length 7 i (by decide) hw
      (Nat.le_trans hi (by decide : 6≤7))
  change (word u++periodicRow (304*k) R u).getD (1+(R 0).length+i) 0=
    (periodicRow (304*k) R u).getD ((R 0).length-(7-i)) 0
  rw [hj]
  exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
    ((R 0).length-(7-i))


private theorem fourteen_early_exact
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=0) :
    (A 10 1=9 ∧ A 10 2=1 ∧ A 10 3=14 ∧
      A 10 4=1 ∧ A 10 5=1 ∧ A 10 6=13) ∧
    (H 10 1=0 ∧ H 10 2=0 ∧ H 10 3=1 ∧
      H 10 4=0 ∧ H 10 5=0 ∧ H 10 6=1) ∧ H 9 1=1 := by
  rcases start with ⟨a91,a92,a93,a94,a95,a96⟩
  have h97 : H 9 7=0 := tr.high_end 9
  have h107 : H 10 7=1 := tr.high_end 10
  have hi96 : H 9 6=0 := by
    simpa only [a96,h97] using tr.high 9 6 (by decide)
  have hi95 : H 9 5=1 := by
    simpa only [a95,hi96] using tr.high 9 5 (by decide)
  have hi94 : H 9 4=1 := by
    simpa only [a94,hi95] using tr.high 9 4 (by decide)
  have hi93 : H 9 3=0 := by
    simpa only [a93,hi94] using tr.high 9 3 (by decide)
  have hi92 : H 9 2=1 := by
    simpa only [a92,hi93] using tr.high 9 2 (by decide)
  have hi91 : H 9 1=1 := by
    simpa only [a91,hi92] using tr.high 9 1 (by decide)
  have lo92 : L 9 2=1 := by
    simpa only [a91,he] using tr.low 9 1 (by decide)
  have lo93 : L 9 3=1 := by
    simpa only [a92,lo92] using tr.low 9 2 (by decide)
  have lo94 : L 9 4=0 := by
    simpa only [a93,lo93] using tr.low 9 3 (by decide)
  have lo95 : L 9 5=1 := by
    simpa only [a94,lo94] using tr.low 9 4 (by decide)
  have lo96 : L 9 6=1 := by
    simpa only [a95,lo95] using tr.low 9 5 (by decide)
  have a101 : A 10 1=9 := by
    simpa only [a91,he,hi92] using tr.odd9 1 (by decide)
  have a102 : A 10 2=1 := by
    simpa only [a92,lo92,hi93] using tr.odd9 2 (by decide)
  have a103 : A 10 3=14 := by
    simpa only [a93,lo93,hi94] using tr.odd9 3 (by decide)
  have a104 : A 10 4=1 := by
    simpa only [a94,lo94,hi95] using tr.odd9 4 (by decide)
  have a105 : A 10 5=1 := by
    simpa only [a95,lo95,hi96] using tr.odd9 5 (by decide)
  have a106 : A 10 6=13 := by
    simpa only [a96,lo96,h97] using tr.odd9 6 (by decide)
  have hi106 : H 10 6=1 := by
    simpa only [a106,h107] using tr.high 10 6 (by decide)
  have hi105 : H 10 5=0 := by
    simpa only [a105,hi106] using tr.high 10 5 (by decide)
  have hi104 : H 10 4=0 := by
    simpa only [a104,hi105] using tr.high 10 4 (by decide)
  have hi103 : H 10 3=1 := by
    simpa only [a103,hi104] using tr.high 10 3 (by decide)
  have hi102 : H 10 2=0 := by
    simpa only [a102,hi103] using tr.high 10 2 (by decide)
  have hi101 : H 10 1=0 := by
    simpa only [a101,hi102] using tr.high 10 1 (by decide)
  exact ⟨⟨a101,a102,a103,a104,a105,a106⟩,
    ⟨hi101,hi102,hi103,hi104,hi105,hi106⟩,hi91⟩

private theorem fourteen_eleven_profile
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=0) (hf : L 10 1=1) :
    (A 11 2=11 ∧ A 11 3=6 ∧ A 11 4=6 ∧ A 11 5=2 ∧ A 11 6=5) ∧
    A 11 1=A 10 0%10 ∧
    A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by

  have exactEarly := fourteen_early_exact A L H tr start he
  rcases exactEarly with ⟨⟨a101,a102,a103,a104,a105,a106⟩,
    ⟨hi101,hi102,hi103,hi104,hi105,hi106⟩,hi91⟩
  have lo102 : L 10 2=1 := by
    simpa only [a101,hf] using tr.low 10 1 (by decide)
  have lo103 : L 10 3=0 := by
    simpa only [a102,lo102] using tr.low 10 2 (by decide)
  have lo104 : L 10 4=1 := by
    simpa only [a103,lo103] using tr.low 10 3 (by decide)
  have lo105 : L 10 5=0 := by
    simpa only [a104,lo104] using tr.low 10 4 (by decide)
  have lo106 : L 10 6=0 := by
    simpa only [a105,lo105] using tr.low 10 5 (by decide)
  have a112 : A 11 2=11 := by
    simpa only [a102,lo102,a101,hi102] using tr.even10 2 (by decide) (by decide)
  have a113 : A 11 3=6 := by
    simpa only [a103,lo103,a102,hi103] using tr.even10 3 (by decide) (by decide)
  have a114 : A 11 4=6 := by
    simpa only [a104,lo104,a103,hi104] using tr.even10 4 (by decide) (by decide)
  have a115 : A 11 5=2 := by
    simpa only [a105,lo105,a104,hi105] using tr.even10 5 (by decide) (by decide)
  have a116 : A 11 6=5 := by
    simpa only [a106,lo106,a105,hi106] using tr.even10 6 (by decide) (by decide)
  have a111 : A 11 1=A 10 0%10 := by
    simpa only [a101,hf,hi101,Nat.add_zero,Nat.zero_add] using tr.even10 1 (by decide) (by decide)
  have image : A 10 0=(A 9 0+L 9 0)%10+(A 9 0+1)%10 := by
    simpa only [hi91] using tr.odd9 0 (by decide)
  exact ⟨⟨a112,a113,a114,a115,a116⟩,a111,image⟩

private theorem fourteen_boundary_fiber
    (p l v m x s : Nat)
    (hl : l≤1) (hv : v≤18) (hm : m≤1) (hs : s≤1)
    (he : (p+l)/10=0)
    (himage : v=(p+l)%10+(p+1)%10)
    (hf : (v+m)/10=1)
    (hx : x=v%10)
    (ht : (x+s)/10=1) :
    (p=4 ∨ p=9) ∧ l=0 ∧ m=1 ∧ x=9 ∧ s=1 := by
  have smallp : p≤9 := by omega
  have v9 : v=9 := by
    by_cases smallv : v<10 <;> omega
  have m1 : m=1 := by omega
  have x9 : x=9 := by omega
  have s1 : s=1 := by omega
  by_cases p9 : p=9
  · exact ⟨Or.inr p9,by omega,m1,x9,s1⟩
  · have lowerp : p<9 := by omega
    have linear : v=2*p+l+1 := by omega
    have p4 : p=4 := by omega
    exact ⟨Or.inl p4,by omega,m1,x9,s1⟩

/-- The q=14 arm retains only seventh-last four or nine, with actual correlated
low scans. Every row belongs to the SAME positive 304*k return. The q14 inlet
hypotheses are explicit; this theorem asserts no occurrence or realization. -/
theorem returning_phase_nine_fourteen_boundary_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=14)
    (he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=1) :
    fifthLastLowAtEleven k R=1 ∧
    (capCell k R 9 7=4 ∨ capCell k R 9 7=9) ∧
    lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length)=0 ∧
    lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (1+(R 0).length)=1 ∧
    capCell k R 11 6=9 ∧
    lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (2+(R 0).length)=1 := by
  let A := earlyCell k R
  let L := earlyLow k R
  let H := earlyHigh k R
  have tr : EarlyTrace A L H := actual_early_trace k R hk h
  have index1 : 1+(R 0).length+1=2+(R 0).length :=
    Nat.add_right_comm 1 (R 0).length 1
  have index2 : 1+(R 0).length+2=3+(R 0).length :=
    Nat.add_right_comm 1 (R 0).length 2
  have start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6 :=
    ⟨(early_cap k R hw 9 1 (by decide)).trans hq,
     (early_cap k R hw 9 2 (by decide)).trans hy,
     (early_cap k R hw 9 3 (by decide)).trans ha,
     (early_cap k R hw 9 4 (by decide)).trans hb,
     (early_cap k R hw 9 5 (by decide)).trans hc,
     (early_cap k R hw 9 6 (by decide)).trans hd⟩
  have e0 : L 9 1=0 := by
    simpa only [L,earlyLow,index1,sixthLastLowAtNine] using he
  have f1 : L 10 1=1 := by
    simpa only [L,earlyLow,index1,sixthLastLowAtTen] using hf
  have early := fourteen_eleven_profile A L H tr start e0 f1
  have t1 := actual_eleven_inlet_one k R hk h (Nat.le_trans (by decide : 5≤7) hw)
    ((early_cap k R hw 11 2 (by decide)).symm.trans early.1.1)
    ((early_cap k R hw 11 3 (by decide)).symm.trans early.1.2.1)
    ((early_cap k R hw 11 4 (by decide)).symm.trans early.1.2.2.1)
    ((early_cap k R hw 11 5 (by decide)).symm.trans early.1.2.2.2.1)
    ((early_cap k R hw 11 6 (by decide)).symm.trans early.1.2.2.2.2)
  have lt1 : L 11 2=1 := by
    simpa only [L,earlyLow,index2,fifthLastLowAtEleven] using t1
  have low90 : L 9 1=(A 9 0+L 9 0)/10 := tr.low 9 0 (by decide)
  have low100 : L 10 1=(A 10 0+L 10 0)/10 := tr.low 10 0 (by decide)
  have low111 : L 11 2=(A 11 1+L 11 1)/10 := tr.low 11 1 (by decide)
  have fiber := fourteen_boundary_fiber
    (A 9 0) (L 9 0) (A 10 0) (L 10 0) (A 11 1) (L 11 1)
    (tr.low_bound 9 0) (tr.coeff_bound 10 0)
    (tr.low_bound 10 0) (tr.low_bound 11 1)
    (low90.symm.trans e0) early.2.2 (low100.symm.trans f1)
    early.2.1 (low111.symm.trans lt1)
  have p_boundary : capCell k R 9 7=4 ∨ capCell k R 9 7=9 := by
    rcases fiber.1 with p4 | p9
    · exact Or.inl ((early_cap k R hw 9 0 (by decide)).symm.trans p4)
    · exact Or.inr ((early_cap k R hw 9 0 (by decide)).symm.trans p9)
  have low9 : lowAt (fullRow k R 9) (rightFrameAt 9).lowIn (1+(R 0).length)=0 := by
    simpa only [L,earlyLow,Nat.add_zero] using fiber.2.1
  have low10 : lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (1+(R 0).length)=1 := by
    simpa only [L,earlyLow,Nat.add_zero] using fiber.2.2.1
  have q11 : capCell k R 11 6=9 :=
    (early_cap k R hw 11 1 (by decide)).symm.trans fiber.2.2.2.1
  have low11 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (2+(R 0).length)=1 := by
    simpa only [L,earlyLow,index1] using fiber.2.2.2.2
  exact ⟨t1,p_boundary,low9,low10,q11,low11⟩


private theorem predecessor_nine
    (p l h c m : Nat) (hp : p≤18) (hl : l≤1) (hm : m≤1)
    (hlo : 1=(p+l)/10) (hhi : h=p/10)
    (hc : c=p%10) (hn : 1=(c+m)/10) :
    p=9 ∧ l=1 ∧ h=0 ∧ m=1 := by
  have p9 : p=9 := by
    by_cases small : p<10 <;> omega
  exact ⟨p9,by omega,by omega,by omega⟩

/-- The fixed actual phase10 prefix prevents a nine/one/zero state whose
phase11 outgoing low carry is one. All scans belong to the SAME return. -/
private theorem actual_phase_ten_nine_state_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (j : Nat) (hj : j<(fullRow k R 10).length)
    (hb : cell (fullRow k R 10) j=9)
    (hl : lowAt (fullRow k R 10) (rightFrameAt 10).lowIn j=1)
    (hh : highAt (fullRow k R 10) (rightFrameAt 10).highIn j=0)
    (hm : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn (j+1)=1) :
    False := by
  let Q := fun u => fullRow k R u
  let B := fun i => cell (Q 10) i
  let C := fun i => cell (Q 11) i
  let L := fun i => lowAt (Q 10) (rightFrameAt 10).lowIn i
  let H := fun i => highAt (Q 10) (rightFrameAt 10).highIn i
  let M := fun i => lowAt (Q 11) (rightFrameAt 11).lowIn i
  have edge10 : Accept (rightFrameAt 10) (Q 10) (Q 11) :=
    existingPhaseElevenEdge k R hk h 10
  have edge11 : Accept (rightFrameAt 11) (Q 11) (Q 12) :=
    existingPhaseElevenEdge k R hk h 11
  have hlen : (Q 10).length=(Q 11).length := by
    have p10 := (existingPhaseElevenPorts 10).1
    have p11 := (existingPhaseElevenPorts 11).1
    have w10 := existingPhaseElevenWidth k R hk h 10
    have w11 := existingPhaseElevenWidth k R hk h 11
    simp only [Q,fullRow,List.length_append,p10,p11,w10,w11]
  have boundB (i : Nat) : B i≤18 :=
    existingPhaseElevenCellBound (Q 10) edge10.1 i
  have boundL (i : Nat) : L i≤1 :=
    existingPhaseElevenLowBound (Q 10) edge10.1 (rightFrameAt 10).lowIn i
      (low_in_le 10)
  have boundM (i : Nat) : M i≤1 :=
    existingPhaseElevenLowBound (Q 11) edge11.1 (rightFrameAt 11).lowIn i
      (low_in_le 11)
  have tenth : (9+1)%10=0 := by decide
  have propagate : ∀ i, i<(Q 10).length →
      B i=9 ∧ L i=1 ∧ H i=0 ∧ M (i+1)=1 → B 0=9 := by
    intro i
    induction i with
    | zero =>
      intro hi hs
      exact hs.1
    | succ i ih =>
      intro hi hs
      have hi0 : i<(Q 10).length := Nat.lt_trans (Nat.lt_succ_self i) hi
      have hi11 : i+1<(Q 11).length := by rw [←hlen]; exact hi
      have low10 : L (i+1)=(B i+L i)/10 :=
        existingPhaseElevenLowSucc (Q 10) (rightFrameAt 10).lowIn i hi0
      have high10 : H i=(B i+H (i+1))/10 :=
        existingPhaseElevenHighSucc (Q 10) (rightFrameAt 10).highIn i hi0
      have low11 : M ((i+1)+1)=(C (i+1)+M (i+1))/10 :=
        existingPhaseElevenLowSucc (Q 11) (rightFrameAt 11).lowIn (i+1) hi11
      have crop : (rightFrameAt 10).targetLeft.length=0 := rfl
      have parity : 10%2=0 := by decide
      have step := right_cap_interior_step 10 (i+1) (Q 10) (Q 11)
        edge10 (Nat.succ_pos i) hi (by rw [crop]; exact Nat.zero_le _)
        (by rw [crop,Nat.sub_zero] <;> exact hi11)
      have step' : C (i+1)=(B (i+1)+L (i+1))%10+(B i+H (i+1))%10 := by
        simpa only [B,C,L,H,cell,crop,Nat.sub_zero,parity,ite_true,
          Nat.add_sub_cancel] using step
      have clo : 1=(B i+L i)/10 := hs.2.1.symm.trans low10
      have chi : H i=B i/10 := by
        simpa only [hs.2.2.1,Nat.add_zero] using high10
      have cc : C (i+1)=B i%10 := by
        simpa only [hs.1,hs.2.1,hs.2.2.1,tenth,Nat.add_zero,Nat.zero_add] using step'
      have cn : 1=(C (i+1)+M (i+1))/10 := hs.2.2.2.symm.trans low11
      have prev := predecessor_nine (B i) (L i) (H i) (C (i+1)) (M (i+1))
        (boundB i) (boundL i) (boundM (i+1)) clo chi cc cn
      exact ih hi0 prev
  have forced : B 0=9 := propagate j hj ⟨hb,hl,hh,hm⟩
  have anchor : B 0=16 := by
    change ((word 10)++periodicRow (304*k) R 10).getD 0 0=16
    rfl
  exact (by decide : (16:Nat)≠9) (anchor.symm.trans forced)


private theorem fourteen_phase_ten_sixth_state
    (A L H : Nat → Nat → Nat) (tr : EarlyTrace A L H)
    (start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6)
    (he : L 9 1=0) :
    A 10 1=9 ∧ H 10 1=0 := by

  have exactEarly := fourteen_early_exact A L H tr start he
  exact ⟨exactEarly.1.1,exactEarly.2.1.1⟩

/-- The explicit q14 zero/one inlet arm is impossible for the SAME
positive 304*k return. This does not infer the phase10 inlet hypothesis. -/
theorem returning_phase_nine_fourteen_inlet_pair_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=14)
    (he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=1) :
    False := by
  let A := earlyCell k R
  let L := earlyLow k R
  let H := earlyHigh k R
  have tr : EarlyTrace A L H := actual_early_trace k R hk h
  have index1 : 1+(R 0).length+1=2+(R 0).length :=
    Nat.add_right_comm 1 (R 0).length 1
  have index2 : (2+(R 0).length)+1=3+(R 0).length :=
    Nat.add_right_comm 2 (R 0).length 1
  have start : A 9 1=14 ∧ A 9 2=10 ∧ A 9 3=6 ∧
      A 9 4=10 ∧ A 9 5=10 ∧ A 9 6=6 :=
    ⟨(early_cap k R hw 9 1 (by decide)).trans hq,
     (early_cap k R hw 9 2 (by decide)).trans hy,
     (early_cap k R hw 9 3 (by decide)).trans ha,
     (early_cap k R hw 9 4 (by decide)).trans hb,
     (early_cap k R hw 9 5 (by decide)).trans hc,
     (early_cap k R hw 9 6 (by decide)).trans hd⟩
  have e0 : L 9 1=0 := by
    simpa only [L,earlyLow,index1,sixthLastLowAtNine] using he
  have state := fourteen_phase_ten_sixth_state A L H tr start e0
  have profile := returning_phase_nine_fourteen_boundary_profile
    k R hk h hw ha hb hc hd hy hq he hf
  have jbound : 2+(R 0).length<(fullRow k R 10).length := by
    have ports := (existingPhaseElevenPorts 10).1
    have width := existingPhaseElevenWidth k R hk h 10
    simpa only [fullRow,List.length_append,ports,width] using
      (Nat.add_lt_add_right (by decide : 2<8) (R 0).length)
  have b9 : cell (fullRow k R 10) (2+(R 0).length)=9 := by
    simpa only [A,earlyCell,index1] using state.1
  have high0 : highAt (fullRow k R 10) (rightFrameAt 10).highIn (2+(R 0).length)=0 := by
    simpa only [H,earlyHigh,index1] using state.2
  have low1 : lowAt (fullRow k R 10) (rightFrameAt 10).lowIn (2+(R 0).length)=1 := hf
  have next1 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn
      ((2+(R 0).length)+1)=1 := by
    simpa only [index2,fifthLastLowAtEleven] using profile.1
  exact actual_phase_ten_nine_state_impossible k R hk h
    (2+(R 0).length) jbound b9 low1 high0 next1

#print axioms returning_phase_nine_fourteen_boundary_profile
#print axioms returning_phase_nine_fourteen_inlet_pair_impossible
end NeutralNineCap.EightBulkFourteenSeventhBoundary
