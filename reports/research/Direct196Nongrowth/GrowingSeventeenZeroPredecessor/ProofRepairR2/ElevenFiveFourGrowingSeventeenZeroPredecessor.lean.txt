import P196.Foundations.LychrelDigitSums

/- The surviving middle17/zero branch fixes three columns of the actual older predecessor.
   No value of a v is assumed: the consecutive17,0 pair suffices. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem seventeen_zero_carries
    (digit previousBack low nextLow back nextBack : Nat)
    (hDigit : digit≤9) (hPreviousBack : previousBack≤9)
    (hLow : low≤1) (hBack : back≤1) (hNextBack : nextBack≤1)
    (hBalance : digit+10*nextLow+nextBack=10*back+low)
    (hMiddle : digit+previousBack=17) :
    digit=9 ∧ previousBack=8 ∧ low=0 ∧ nextLow=0 ∧ back=1 ∧ nextBack=1 := by
  omega

theorem growing_seventeen_zero_predecessor
    (f a : Nat → Nat) (F A v : Nat)
    (hf : Admissible F f) (hAF : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hRoom : v+2<A) (hSeventeen : a (v+1)=17) (hZero : a (v+2)=0) :
    f v=7 ∧ f (v+1)=9 ∧ f (v+2)=10 ∧
    carry f (v+1)=0 ∧ carry f (v+2)=0 ∧ carry f (v+3)=1 ∧
    backCarry f F v=0 ∧ backCarry f F (v+1)=1 ∧ backCarry f F (v+2)=1 := by
  have hZeroNext : nextColumns f F (v+2)=0 :=
    (hfa (v+2) hRoom).trans hZero
  have hRoomF : v+2<F+1 := by omega
  have hZeroDigits := next_zero_overflow f F (v+2) hf.1 hfg hRoomF hZeroNext
  have hv : v<F := by omega
  have hp : v+1<F := by omega
  have hs : v+2<F := hZeroDigits.2.1
  have hpA : v+1<A := by omega
  have hBackZero := hZeroDigits.2.2.2
  change backOutput f F (v+1)=0 at hBackZero

  have hMirror : F-(v+1)<F := by omega
  have hIndex : F-(v+1)=F-1-v := by omega
  have hDelayed : extended f F (F-(v+1))=backOutput f F v := by
    rw [extended,if_pos hMirror]
    change output f (F-(v+1))=output f (F-1-v)
    rw [hIndex]
  have hEmit := folded_emission_overflow f F (v+1) hp hfg
  change nextColumns f F (v+1)=output f (v+1)+extended f F (F-(v+1)) at hEmit
  rw [hfa (v+1) hpA,hSeventeen,hDelayed] at hEmit

  have hLowP := column_equation f (v+1)
  have hBackP := back_column_equation f F (v+1) hf.2.2.2.1 hp
  rw [hBackZero] at hBackP
  have hBalance :
      output f (v+1)+10*carry f (v+2)+backCarry f F (v+2)=
        10*backCarry f F (v+1)+carry f (v+1) := by
    have hv12 : v+1+1=v+2 := by omega
    rw [hv12] at hLowP hBackP
    omega
  have hForced := seventeen_zero_carries
    (output f (v+1)) (backOutput f F v) (carry f (v+1))
    (carry f (v+2)) (backCarry f F (v+1)) (backCarry f F (v+2))
    (output_bounded f (v+1)) (output_bounded f (F-1-v))
    (carry_bounded f F hf.2.2.1 (v+1) (Nat.le_of_lt hp))
    (backCarry_bounded f F (v+1) hf.2.2.1)
    (backCarry_bounded f F (v+2) hf.2.2.1) hBalance hEmit.symm
  obtain ⟨hDigitNine,hBackEight,hLowZero,hNextLowZero,hBackOne,hNextBackOne⟩ := hForced
  have hFNine : f (v+1)=9 := by omega

  have hLowV := column_equation f v
  have hBackV := back_column_equation f F v hf.2.2.2.1 hv
  have hDigitV := output_bounded f v
  have hSeven : f v=7 ∧ backCarry f F v=0 := by omega

  have hLowS := column_equation f (v+2)
  have hBackS := back_column_equation f F (v+2) hf.2.2.2.1 hs
  have hNextBackBound := backCarry_bounded f F (v+3) hf.2.2.1
  have hNextLowBound := carry_bounded f F hf.2.2.1 (v+3) (by omega)
  have hZeroOutput : output f (v+2)=0 := hZeroDigits.2.2.1
  have hTen : f (v+2)=10 ∧ carry f (v+3)=1 := by
    have hv23 : v+2+1=v+3 := by omega
    rw [hv23] at hLowS hBackS
    omega
  exact ⟨hSeven.1,hFNine,hTen.1,hLowZero,hNextLowZero,hTen.2,
    hSeven.2,hBackOne,hNextBackOne⟩

#print axioms growing_seventeen_zero_predecessor
end P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor
