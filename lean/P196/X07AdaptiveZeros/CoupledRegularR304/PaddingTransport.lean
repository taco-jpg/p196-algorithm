import P196.X07AdaptiveZeros.CoupledRegularR304.PaddingBounds
import P196.X07AdaptiveZeros.CoupledRegularR304.PaddingInitial
import P196.X07AdaptiveZeros.ZeroPadding

/-! Uniform transport of the already accepted finite r=304 paired trajectory.
No new trajectory is evaluated. The only source-row requirements are the two
saved zero columns at the fixed insertion cut. The final row need not retain
two zero columns. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open ZeroInsertion ZeroPadding
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem next_width_congr (q q' : Nat → Nat) (L : Nat)
    (he : ∀ i, i<L → q i=q' i) : nextWidth q L=nextWidth q' L := by
  simp only [nextWidth,carry_congr_upto q q' L he L (Nat.le_refl L)]

private theorem next_columns_congr (q q' : Nat → Nat) (L i : Nat)
    (he : ∀ j, j<L → q j=q' j) (hi : i<nextWidth q L) :
    nextColumns q L i=nextColumns q' L i := by
  have hc := carry_congr_upto q q' L he L (Nat.le_refl L)
  by_cases hg : carry q L=0
  · have hg' : carry q' L=0 := hc.symm.trans hg
    have hil : i<L := by simpa only [nextWidth,hg,if_pos] using hi
    simp only [nextColumns,hg,hg',if_pos,columnSum,reflected]
    rw [output_congr_upto q q' L he i hil,
      output_congr_upto q q' L he (L-1-i) (by omega)]
  · have hg' : ¬carry q' L=0 := by omega
    simp only [nextColumns,hg,hg',if_neg,if_false,columnSum,reflected,
      extended_congr_upto q q' L he]

def paddedModel (d h : Nat) : Nat × (Nat → Nat) :=
  iterPairs (regularColumns (304+d)) (phaseWord 16 (304+d)).length h

private theorem model_next (h : Nat) :
    model (h+1)=(nextWidth (model h).2 (model h).1,
      nextColumns (model h).2 (model h).1) := by
  simp only [model,iterPairs]

private theorem padded_model_next (d h : Nat) :
    paddedModel d (h+1)=(nextWidth (paddedModel d h).2 (paddedModel d h).1,
      nextColumns (paddedModel d h).2 (paddedModel d h).1) := by
  simp only [paddedModel,iterPairs]

attribute [local irreducible] model paddedModel

theorem initial_symmetric_padding (d : Nat) :
    regularColumns (304+d)=symmetricPad (regularColumns 304) 618 257 d := by
  simpa only [symmetricPad,Nat.reduceSub] using regular_columns_initial_insertion d

/-- The padded family uses the same actual branches and columns through
all 490 already recorded transitions, including every overflow. -/
theorem regular_model_padding (d h : Nat) (hh : h≤490) :
    (paddedModel d h).1=(model h).1+2*d ∧
    ∀ i, i<(paddedModel d h).1 →
      (paddedModel d h).2 i=symmetricPad (model h).2 (model h).1 257 d i := by
  induction h with
  | zero =>
      have h0 : (phaseWord 16 304).length=618 := by
        simpa using phase16_length 304 (by omega)
      have hd := phase16_length (304+d) (by omega)
      constructor
      · simpa only [paddedModel,model,iterPairs] using
          (show (phaseWord 16 (304+d)).length=(phaseWord 16 304).length+2*d by omega)
      · intro i _hi
        simpa only [paddedModel,model,iterPairs,h0] using
          congrFun (initial_symmetric_padding d) i
  | succ h ih =>
      have hp := ih (by omega)
      have ha : Admissible (model h).1 (model h).2 := by
        simpa only [model] using
          iterPairs_admissible (regularColumns 304) (phaseWord 16 304).length h
            (regular_admissible 304)
      have hw := model_padding_width h (by omega)
      have hz := model_padding_zeros h (by omega)
      have he : ∀ i, i<(model h).1+2*d →
          (paddedModel d h).2 i=symmetricPad (model h).2 (model h).1 257 d i := by
        intro i hi
        exact hp.2 i (by omega)
      have hwidth := ZeroPadding.next_width (model h).2 (model h).1 257 d ha
        (by omega) (by omega) hz.1 hz.2
      have hsame := next_width_congr (paddedModel d h).2
        (symmetricPad (model h).2 (model h).1 257 d) ((model h).1+2*d) he
      have hnext : (paddedModel d (h+1)).1=(model (h+1)).1+2*d := by
        rw [padded_model_next,model_next]
        change nextWidth (paddedModel d h).2 (paddedModel d h).1=
          nextWidth (model h).2 (model h).1+2*d
        rw [hp.1,hsame,hwidth]
      refine ⟨hnext,?_⟩
      intro i hi
      have hiold : i<nextWidth (paddedModel d h).2 ((model h).1+2*d) := by
        simpa only [padded_model_next,hp.1] using hi
      have hitarget : i<nextWidth (model h).2 (model h).1+2*d := by
        rw [hnext] at hi
        simpa only [model_next] using hi
      rw [padded_model_next,model_next]
      change nextColumns (paddedModel d h).2 (paddedModel d h).1 i=
        symmetricPad (nextColumns (model h).2 (model h).1)
          (nextWidth (model h).2 (model h).1) 257 d i
      rw [hp.1]
      exact (next_columns_congr (paddedModel d h).2
        (symmetricPad (model h).2 (model h).1 257 d) ((model h).1+2*d) i he hiold).trans
          (ZeroPadding.next_columns (model h).2 (model h).1 257 d ha
            (by omega) (by omega) hz.1 hz.2 i hitarget)

/-- Source and terminal widths are those of the accepted trace plus 2*d. -/
theorem regular_padded_width (d h : Nat) (hh : h≤490) :
    (paddedModel d h).1=(row h).width+2*d := by
  rw [(regular_model_padding d h hh).1,(recorded_model_representation h hh).1]

#print axioms initial_symmetric_padding
#print axioms regular_model_padding
#print axioms regular_padded_width
end X07AdaptiveZeros.CoupledRegularR304
