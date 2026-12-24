import P196.X07AdaptiveZeros.CoupledRegularR304.PaddingTransport
import P196.X07AdaptiveZeros.ZeroPaddingGap

/-! Transport the already tracked regular gap through symmetric zero padding.
The actual padded row agrees with the pure insertion only below its own
width; prefix carry congruence transfers precisely the three carries read by
gapStep. The saved source bounds are used only for the 490 known transitions. -/
namespace X07AdaptiveZeros.CoupledRegularR304

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

attribute [local irreducible] row model paddedModel regularGap

theorem regular_gap_padding (d h : Nat) (hh : h≤490) :
    regularGap (304+d) h=
      ((regularGap 304 h).1,(regularGap 304 h).2+d) := by
  induction h with
  | zero =>
      simp only [regularGap,gapBounds]
  | succ h ih =>
      have hsource : h<490 := by omega
      have hprev := ih (by omega)
      have hp := regular_model_padding d h (by omega)
      have hw := model_padding_width h (by omega)
      have hz := model_padding_zeros h hsource
      have hb := row_padding_source_bounds h hsource
      have hlo : (regularGap 304 h).1≤257 := by
        rw [recorded_model_gap h (by omega)]
        simpa only [Row.gap,Prod.fst] using
          (show (row h).lo≤257 by omega)
      have hhi : 257≤(regularGap 304 h).2 := by
        rw [recorded_model_gap h (by omega)]
        simpa only [Row.gap,Prod.snd] using
          (show 257≤(row h).hi by omega)
      have hupper : (regularGap 304 h).2≤304 := by
        simpa only [regularGap] using
          gapBounds_upper (regularColumns 304) (phaseWord 16 304).length 8 304 h
      have ha : Admissible (model h).1 (model h).2 := by
        simpa only [model] using
          CarryHistory.iterPairs_admissible (regularColumns 304)
            (phaseWord 16 304).length h (regular_admissible 304)
      have he : ∀ i, i<(model h).1+2*d →
          (paddedModel d h).2 i=
            ZeroPadding.symmetricPad (model h).2 (model h).1 257 d i := by
        intro i hi
        exact hp.2 i (by omega)
      have hc := carry_congr_upto (paddedModel d h).2
        (ZeroPadding.symmetricPad (model h).2 (model h).1 257 d)
        ((model h).1+2*d) he
      have hsame :
          gapStep (paddedModel d h).2 ((model h).1+2*d)
            ((regularGap 304 h).1,(regularGap 304 h).2+d)=
          gapStep (ZeroPadding.symmetricPad (model h).2 (model h).1 257 d)
            ((model h).1+2*d)
            ((regularGap 304 h).1,(regularGap 304 h).2+d) := by
        have hg := hc ((model h).1+2*d) (Nat.le_refl _)
        have hl := hc (regularGap 304 h).1 (by omega)
        have hr := hc ((model h).1+2*d-((regularGap 304 h).2+d))
          (Nat.sub_le _ _)
        simp only [gapStep,Prod.fst,Prod.snd,hg,hl,hr]
      have hpad := ZeroPaddingGap.gapStep_symmetricPad
        (model h).2 (model h).1 (regularGap 304 h).1 (regularGap 304 h).2
        257 d ha (by decide) hlo hhi (by omega)
        (by simpa only [Nat.reduceSub] using hz.1) hz.2
      have hstep :
          gapStep (paddedModel d h).2 (paddedModel d h).1
            (regularGap (304+d) h)=
          ((gapStep (model h).2 (model h).1 (regularGap 304 h)).1,
            (gapStep (model h).2 (model h).1 (regularGap 304 h)).2+d) := by
        rw [hprev,hp.1]
        simpa only using hsame.trans hpad
      simpa only [regularGap,gapBounds,model,paddedModel] using hstep

#print axioms regular_gap_padding

end X07AdaptiveZeros.CoupledRegularR304
