import P196.Direct196Overflow.ZeroGapASecondActual

/-! The genuine predecessor of an actual prefix [16,10].
The two local port/emission helpers are exact attributed copies from
Actual196AZeroTagTwoPredecessor. All reflected and low carries below
belong to the same canonical source row. -/

namespace Actual196SixteenTenPredecessor

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def TargetPrefix (q : Nat → Nat) : Prop :=
  q 0=16 ∧ q 1=10

def SourcePorts (q : Nat → Nat) (L : Nat) : Prop :=
  q 0=8 ∧ q 1=5 ∧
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

private theorem overflow_sixteen_impossible (a c : Nat)
    (hc : c=a/10) (he : 16+10*c=a+1) : False := by
  have hr : a%10<10 := Nat.mod_lt a (by decide)
  have hs := Nat.mod_add_div a 10
  rw [← hc] at hs
  omega

private theorem zero_even (k a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hg : (a+r)/10=0)
    (he : 2*k+10*c=2*a+r) :
    a=k ∧ c=0 ∧ r=0 := by
  have hsum : a+r<10 := by omega
  have ha : a<10 := by omega
  have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt ha)
  have hr0 : r=0 := by omega
  have hak : a=k := by omega
  exact ⟨hak,hc0,hr0⟩

/-- Both outer columns force a nongrowing source with exact prefix[8,5]
and four zero boundary carries. -/
theorem sixteen_ten_source_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : TargetPrefix (nextColumns q L)) :
    DecimalDigits.carry q L=0 ∧ SourcePorts q L := by
  change nextColumns q L 0=16 ∧ nextColumns q L 1=10 at hp
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hcL := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  by_cases hg : DecimalDigits.carry q L=0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h08,hc10,hr10⟩ :=
      zero_even 8 (q 0) (DecimalDigits.carry q 1)
        (DecimalDigits.carry q (L-1)) hrb1 hl1 (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr10] at hr1
    simp only [hp.2,hr10,hc10,Nat.add_zero] at he1
    obtain ⟨h15,hc20,hr20⟩ :=
      zero_even 5 (q 1) (DecimalDigits.carry q 2)
        (DecimalDigits.carry q (L-2)) hrb2 hl2 hr1.symm he1
    exact ⟨hg,h08,h15,hc10,hc20,hr10,hr20⟩
  · have hg1 : DecimalDigits.carry q L=1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg1
    rw [hp.1] at he
    exact False.elim (overflow_sixteen_impossible (q 0)
      (DecimalDigits.carry q 1) hl1 he)

/-- This is the ordinary predecessor of the supplied actual row.
Its canonical width and every full addition identity are retained. -/
theorem actual_sixteen_ten_before (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : TargetPrefix (columnSum d L)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      SourcePorts (columnSum e L) L ∧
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
  have hnext : TargetPrefix (nextColumns q K) := by
    change nextColumns q K 0=16 ∧ nextColumns q K 1=10
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  obtain ⟨hg,hports⟩ := sixteen_ten_source_ports q K ha hK hnext
  have hKL : K=L := by
    simpa only [nextWidth,hg,if_true] using hW
  subst K
  exact ⟨e,he,hg,hports,hcols⟩

#print axioms sixteen_ten_source_ports
#print axioms actual_sixteen_ten_before

end Actual196SixteenTenPredecessor
