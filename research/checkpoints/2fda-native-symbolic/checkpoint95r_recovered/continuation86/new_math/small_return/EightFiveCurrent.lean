import P196.Direct196Overflow.ZeroGapASecondActual

/-! Two necessary ordinary predecessors behind [16,10].
Every carry port and every canonical link belongs to the same source row.
The local port/emission helpers are exact attributed copies from
Actual196AZeroTagTwoPredecessor. -/

namespace Actual196EightFivePredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def EightFive (q : Nat → Nat) : Prop := q 0=8 ∧ q 1=5

def FourTwo (q : Nat → Nat) : Prop := q 0=4 ∧ q 1=2

def FourTwoPorts (q : Nat → Nat) (L : Nat) : Prop :=
  FourTwo q ∧ DecimalDigits.carry q 1=0 ∧
    DecimalDigits.carry q 2=0 ∧
    DecimalDigits.carry q (L-1)=0 ∧ DecimalDigits.carry q (L-2)=1

def TwoOnePorts (q : Nat → Nat) (L : Nat) : Prop :=
  q 0=2 ∧ q 1=1 ∧
    DecimalDigits.carry q 1=0 ∧ DecimalDigits.carry q 2=0 ∧
    DecimalDigits.carry q (L-1)=0 ∧ DecimalDigits.carry q (L-2)=0

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem zero_even (k a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hg : (a+r)/10=0)
    (he : 2*k+10*c=2*a+r) :
    a=k ∧ c=0 ∧ r=0 := by
  have hsum : a+r<10 := by omega
  have ha : a<10 := by omega
  have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt ha)
  exact ⟨by omega,hc0,by omega⟩

private theorem zero_odd (k a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hg : (a+r)/10=0)
    (he : (2*k+1)+10*c=2*a+r) :
    a=k ∧ c=0 ∧ r=1 := by
  have hsum : a+r<10 := by omega
  have ha : a<10 := by omega
  have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt ha)
  exact ⟨by omega,hc0,by omega⟩

private theorem growth_gap_impossible (A B a b c d r : Nat)
    (hA : A≤9) (hgap : B+1<A) (hc : c≤1) (hr : r≤1)
    (hg : (a+r)/10=1) (hd : d=(b+c)/10)
    (he0 : A+10*c=a+1) (he1 : B+10*(d+1)=a+b+c+r) : False := by
  have hbits : c=0 ∨ c=1 := by omega
  rcases hbits with hc0 | hc1
  · rw [hc0] at he0
    have ha : a+r<10 := by omega
    have hzero : (a+r)/10=0 := Nat.div_eq_of_lt ha
    omega
  · rw [hc1] at he0 he1 hd
    have hs := Nat.mod_add_div (b+1) 10
    rw [← hd] at hs
    omega

private theorem small_gap_nongrowth (q : Nat → Nat) (L A B : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hA : A≤9) (hgap : B+1<A)
    (h0 : nextColumns q L 0=A) (h1 : nextColumns q L 1=B) :
    DecimalDigits.carry q L=0 := by
  by_cases hg : DecimalDigits.carry q L=0
  · exact hg
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg1 : DecimalDigits.carry q L=1 := by omega
  obtain ⟨_hl1,hl2,_hl3,hr0,_hr1,_hr2⟩ := actual_ports q L ha hL
  have hc := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hr := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have he0 := next_column_overflow_outer q L ha.1 hg1
  rw [h0] at he0
  have he1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L-1+1=L by omega,hg1,h1] at he1
  exact False.elim (growth_gap_impossible A B (q 0) (q 1)
    (DecimalDigits.carry q 1) (DecimalDigits.carry q 2)
    (DecimalDigits.carry q (L-1)) hA hgap hc hr
    (hr0.symm.trans hg1) hl2 he0 (by omega))

/-- Prefix [8,5] has a unique nongrowing two-column predecessor pattern. -/
theorem eight_five_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : EightFive (nextColumns q L)) :
    DecimalDigits.carry q L=0 ∧ FourTwoPorts q L := by
  change nextColumns q L 0=8 ∧ nextColumns q L 1=5 at hp
  have hg := small_gap_nongrowth q L 8 5 ha hL
    (by decide) (by decide) hp.1 hp.2
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
  rw [hp.1] at he0
  obtain ⟨h04,hc10,hr10⟩ :=
    zero_even 4 (q 0) (DecimalDigits.carry q 1)
      (DecimalDigits.carry q (L-1)) hrb1 hl1 (hr0.symm.trans hg) he0
  rw [hc10,Nat.add_zero] at hl2
  rw [hr10] at hr1
  simp only [hp.2,hr10,hc10,Nat.add_zero] at he1
  obtain ⟨h12,hc20,hr21⟩ :=
    zero_odd 2 (q 1) (DecimalDigits.carry q 2)
      (DecimalDigits.carry q (L-2)) hrb2 hl2 hr1.symm he1
  exact ⟨hg,⟨h04,h12⟩,hc10,hc20,hr10,hr21⟩

/-- Prefix [4,2] has a unique nongrowing two-column predecessor pattern. -/
theorem four_two_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : FourTwo (nextColumns q L)) :
    DecimalDigits.carry q L=0 ∧ TwoOnePorts q L := by
  change nextColumns q L 0=4 ∧ nextColumns q L 1=2 at hp
  have hg := small_gap_nongrowth q L 4 2 ha hL
    (by decide) (by decide) hp.1 hp.2
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
  rw [hp.1] at he0
  obtain ⟨h02,hc10,hr10⟩ :=
    zero_even 2 (q 0) (DecimalDigits.carry q 1)
      (DecimalDigits.carry q (L-1)) hrb1 hl1 (hr0.symm.trans hg) he0
  rw [hc10,Nat.add_zero] at hl2
  rw [hr10] at hr1
  simp only [hp.2,hr10,hc10,Nat.add_zero] at he1
  obtain ⟨h11,hc20,hr20⟩ :=
    zero_even 1 (q 1) (DecimalDigits.carry q 2)
      (DecimalDigits.carry q (L-2)) hrb2 hl2 hr1.symm he1
  exact ⟨hg,h02,h11,hc10,hc20,hr10,hr20⟩

/-- The predecessor stays attached to the supplied actual row and every column. -/
theorem actual_eight_five_before (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : EightFive (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      FourTwoPorts (columnSum e L) L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3≤K := by omega
  have hnext : EightFive (nextColumns q K) := by
    change nextColumns q K 0=8 ∧ nextColumns q K 1=5
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  obtain ⟨hg,hports⟩ := eight_five_source_ports q K ha hK hnext
  have hKL : K=L := by
    simpa only [nextWidth,hg,if_true] using hW
  subst K
  exact ⟨e,he,hg,hports,hcols⟩

/-- The predecessor stays attached to the supplied actual row and every column. -/
theorem actual_four_two_before (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : FourTwo (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      TwoOnePorts (columnSum e L) L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3≤K := by omega
  have hnext : FourTwo (nextColumns q K) := by
    change nextColumns q K 0=4 ∧ nextColumns q K 1=2
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  obtain ⟨hg,hports⟩ := four_two_source_ports q K ha hK hnext
  have hKL : K=L := by
    simpa only [nextWidth,hg,if_true] using hW
  subst K
  exact ⟨e,he,hg,hports,hcols⟩

#print axioms eight_five_source_ports
#print axioms four_two_source_ports
#print axioms actual_eight_five_before
#print axioms actual_four_two_before

end Actual196EightFivePredecessors
