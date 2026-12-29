import P196.Direct196Nongrowth.KFourPositiveSmallExitCore

/-!
SOURCE_ONLY_UNCOMPILED imported interface audit.
Six complete public applications and eight complete definition applications.
No source proof is replaced or reconstructed.
-/
open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L)
    (hs : TripleLowCut q L i) (hx : q i=4 ∨ q i=9) :
    TripleNineCut q L (i+1) ∧
      row1 q L i=9 ∧ row2 q L i=9 ∧ row3 q L i=9 := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.four_or_nine_enters_tail q L i hC hi hs hx

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.four_or_nine_enters_tail

example (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i+1<L)
    (hs : TripleLowCut q L i) (hx : q i=6) : q (i+1)≤4 := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.six_exit_next_le_four q L i hC hroom hs hx

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.six_exit_next_le_four

example (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L)
    (hs : TripleNineCut q L i) (hne : q i≠9) : NineHighExit q L i := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.triple_nine_high_exit q L i hC hi hs hne

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.triple_nine_high_exit

example (q : Nat → Nat) (L a k : Nat)
    (hC : LowWordContext q L) (hs : TripleNineCut q L a)
    (hak : a≤k) (hk : 2*k<L) (hhigh : 10≤q k) : NineToHigh q L a k := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.nine_tail_reaches_high q L a k hC hs hak hk hhigh

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.nine_tail_reaches_high

example (G q : Nat → Nat) (W a n v : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hs : GrowingPhase G W a v) (hv : v=13 ∨ v=18)
    (hroom : a+n<W) (hband : ∀ i, a<i → i≤a+n → q i=9) :
    GrowingPhase G W (a+n) (phaseValue v n) := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.growing_nine_phase_walk G q W a n v ha hg hm hs hv hroom hband

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.growing_nine_phase_walk

example (G q : Nat → Nat) (W j k : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hC : LowWordContext q (W+1)) (hj : 2≤j)
    (hs : TripleLowCut q (W+1) j) (hx : q j=4 ∨ q j=9)
    (hG : G j=q j+9) (hGL : carry G (j+1)=1) (hGB : backCarry G W j=1)
    (hjk : j<k) (hk : 2*k<W+1) (hhigh : 10≤q k) :
    FirstHighLanguage G q W j k := by
  exact @Direct196Nongrowth.KFourPositiveSmallExitCore.four_nine_first_high_language G q W j k ha hg hm hC hj hs hx hG hGL hGB hjk hk hhigh

#print axioms Direct196Nongrowth.KFourPositiveSmallExitCore.four_nine_first_high_language

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.TripleNineCut q L i

example (x f h d ql fl hl a b c : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.HighCellData x f h d ql fl hl a b c

example (q : Nat → Nat) (L i : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.NineHighExit q L i

example (q : Nat → Nat) (L a k : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.NineToHigh q L a k

example (G : Nat → Nat) (W i v : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.GrowingPhase G W i v

example (v n : Nat) : Nat :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.phaseValue v n

example (G q : Nat → Nat) (W i v : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.GrowingHighCell G q W i v

example (G q : Nat → Nat) (W j k : Nat) : Prop :=
  @Direct196Nongrowth.KFourPositiveSmallExitCore.FirstHighLanguage G q W j k

