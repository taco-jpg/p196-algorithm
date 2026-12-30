import P196.Foundations.LychrelDigitSums

/-! An original growing-predecessor obstruction for the new
zero-charge absorption family. All carries and output digits belong
to one actual original row. No finite census is evaluated. -/
namespace NeutralNineCap.GrowingAbsorptionPrefix
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem growing_column (L : Nat) (q : Nat→Nat) (i : Nat)
    (hi0 : 0<i) (hi : i<L) (hg : carry q L=1) :
    nextColumns q L i=output q i+output q (L-i) := by
  have hj : L-i<L := by omega
  simpa only [output,extended,if_pos hj] using
    folded_emission_overflow q L i hi hg

/-- The only arithmetic step: an interior residual in1..9 determines
the same low and reflected carry, without enumerating coefficients. -/
private theorem residual_transfer
    (x e eNext f fNext a b previous t s : Nat)
    (he : eNext≤1) (hf : f≤1) (hfn : fNext≤1) (hb : b≤9)
    (hlow : a+10*eNext=x+e)
    (hhigh : b+10*f=x+fNext)
    (hprevious : previous+e=t+f)
    (hcolumn : a+previous=t+s) (hs0 : 1≤s) (hs9 : s≤9) :
    b+eNext=s+fNext := by
  have heq : eNext=f := by omega
  omega

/-- Transfer an actual reflected-digit residual across one original
growing column. Every low and reverse port is the original carry. -/
theorem growing_prefix_residual_transfer
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (i : Nat) (hi0 : 0<i) (hi : i<L) (hg : carry q L=1)
    (t s : Nat) (hs0 : 1≤s) (hs9 : s≤9)
    (hprevious : output q (L-i)+carry q i=t+carry q (L-i))
    (hcolumn : nextColumns q L i=t+s) :
    output q (L-1-i)+carry q (i+1)=s+carry q (L-1-i) := by
  have he:=carry_bounded q L hAd.2.2.1 (i+1) (by omega)
  have hf:=carry_bounded q L hAd.2.2.1 (L-i) (by omega)
  have hfn:=carry_bounded q L hAd.2.2.1 (L-1-i) (by omega)
  have hb:=output_bounded q (L-1-i)
  have hlow:=column_equation q i
  have hsym:=hAd.2.2.2.1 i hi
  have hind : L-1-i+1=L-i := by omega
  have hhigh : output q (L-1-i)+10*carry q (L-i)=
      q i+carry q (L-1-i) := by
    simpa only [hind,← hsym] using column_equation q (L-1-i)
  have ho : output q i+output q (L-i)=t+s :=
    (growing_column L q i hi0 hi hg).symm.trans hcolumn
  exact residual_transfer
    (q i) (carry q i) (carry q (i+1))
    (carry q (L-i)) (carry q (L-1-i))
    (output q i) (output q (L-1-i)) (output q (L-i)) t s
    he hf hfn hb hlow hhigh hprevious ho hs0 hs9

private theorem head_eight_residual
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 1≤L) (hg : carry q L=1) (h0 : nextColumns q L 0=8) :
    output q (L-1)+carry q 1=8+carry q (L-1) := by
  have he:=carry_bounded q L hAd.2.2.1 1 (by omega)
  have hf:=carry_bounded q L hAd.2.2.1 (L-1) (by omega)
  have hb:=output_bounded q (L-1)
  have hsym : q (L-1)=q 0 := by
    simpa only [Nat.sub_zero] using (hAd.2.2.2.1 0 hAd.1).symm
  have hind : L-1+1=L := by omega
  have hh : output q (L-1)+10=q 0+carry q (L-1) := by
    simpa only [hind,hg,Nat.mul_one,hsym] using column_equation q (L-1)
  have ho:=next_column_overflow_outer q L hAd.1 hg
  rw [h0] at ho
  omega

/-- At every original width>=7, a growing successor beginning
8,12,9,14,11,11 must have seventh coefficient at least8. -/
theorem growing_six_prefix_seventh_lower
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 7≤L) (hg : carry q L=1)
    (h0 : nextColumns q L 0=8)
    (h1 : nextColumns q L 1=12)
    (h2 : nextColumns q L 2=9)
    (h3 : nextColumns q L 3=14)
    (h4 : nextColumns q L 4=11)
    (h5 : nextColumns q L 5=11) :
    8≤nextColumns q L 6 := by
  have p0:=head_eight_residual L q hAd (by omega) hg h0
  have p1 : output q (L-2)+carry q 2=4+carry q (L-2) := by
    simpa only [show L-1-1=L-2 by omega] using
      growing_prefix_residual_transfer L q hAd 1 (by omega) (by omega) hg
        8 4 (by omega) (by omega) p0 h1
  have p2 : output q (L-3)+carry q 3=5+carry q (L-3) := by
    simpa only [show L-1-2=L-3 by omega] using
      growing_prefix_residual_transfer L q hAd 2 (by omega) (by omega) hg
        4 5 (by omega) (by omega) p1 h2
  have p3 : output q (L-4)+carry q 4=9+carry q (L-4) := by
    simpa only [show L-1-3=L-4 by omega] using
      growing_prefix_residual_transfer L q hAd 3 (by omega) (by omega) hg
        5 9 (by omega) (by omega) p2 h3
  have p4 : output q (L-5)+carry q 5=2+carry q (L-5) := by
    simpa only [show L-1-4=L-5 by omega] using
      growing_prefix_residual_transfer L q hAd 4 (by omega) (by omega) hg
        9 2 (by omega) (by omega) p3 h4
  have p5 : output q (L-6)+carry q 6=9+carry q (L-6) := by
    simpa only [show L-1-5=L-6 by omega] using
      growing_prefix_residual_transfer L q hAd 5 (by omega) (by omega) hg
        2 9 (by omega) (by omega) p4 h5
  have he:=carry_bounded q L hAd.2.2.1 6 (by omega)
  have ho:=growing_column L q 6 (by omega) (by omega) hg
  omega

/-- Consequently the seven-symbol prefix of the zero-charge family
cannot be the successor of an original growing row of width>=7. -/
theorem growing_seven_prefix_excluded
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hL : 7≤L) (hg : carry q L=1)
    (h0 : nextColumns q L 0=8)
    (h1 : nextColumns q L 1=12)
    (h2 : nextColumns q L 2=9)
    (h3 : nextColumns q L 3=14)
    (h4 : nextColumns q L 4=11)
    (h5 : nextColumns q L 5=11)
    (h6 : nextColumns q L 6=1) : False := by
  have h:=growing_six_prefix_seventh_lower L q hAd hL hg h0 h1 h2 h3 h4 h5
  omega

#print axioms growing_prefix_residual_transfer
#print axioms growing_six_prefix_seventh_lower
#print axioms growing_seven_prefix_excluded
end NeutralNineCap.GrowingAbsorptionPrefix
