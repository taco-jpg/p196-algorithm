import P196.DigitCarry.RunDynamics.BandBudgets.Returns

/-! REPORT220 Theorem6: equal entering carries turn a neutral band into
one fixed extreme, and a long central neutral band cannot return in a
fixed positive time. The protected interval and width are both actual. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

def neutralImage (q : Nat → Nat) (L a b : Nat) : Nat :=
  9*(2-carry q a-carry q (L-b))

theorem nine_protected_step (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b 9) :
    Band (nextColumns q L) (a+1) (b-1+carry q L) (neutralImage q L a b) := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  intro i hi hj
  by_cases hg : carry q L=0
  · exact nine_run_no_overflow q L a b ha hab hb hr hg i (by omega) (by omega)
  · exact nine_run_overflow q L a b ha hab hb hr (by omega) i hi (by omega)

theorem equal_carries_extreme (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (he : carry q a=carry q (L-b)) :
    neutralImage q L a b=0 ∨ neutralImage q L a b=18 := by
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  unfold neutralImage
  omega

theorem neutral_extreme_core (q : Nat → Nat) (L a b m : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b 9)
    (he : carry q a=carry q (L-b)) (hm : 0<m)
    (hsize : a+2*m<b+overflows q L m) :
    (neutralImage q L a b=0 ∨ neutralImage q L a b=18) ∧
      Band (iterPairs q L m).2 (a+m) (b+overflows q L m-m) (neutralImage q L a b) := by
  have hx := equal_carries_extreme q L a b ha hab hb he
  refine ⟨hx,?_⟩
  have hn : neutralImage q L a b≠9 := by omega
  have hF : F (neutralImage q L a b)=neutralImage q L a b := by
    rcases hx with hx | hx <;> rw [hx] <;> rfl
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m=0
    · subst m
      have hfirst := nine_protected_step q L a b ha hab hb hr
      have heq : b+carry q L-1=b-1+carry q L := by omega
      simpa only [iterPairs,overflows,sumN,clockAt,Nat.add_zero,Nat.zero_add,heq] using hfirst
    · have hc := clock_bit q L m ha
      have hk := overflows_le q L m ha
      have hw := iter_width q L m ha
      have hnext : overflows q L (m+1)=overflows q L m+clockAt q L m := rfl
      rw [hnext] at hsize ⊢
      have hp : a+2*m<b+overflows q L m := by omega
      have hh := protected_step (iterPairs q L m).2 (iterPairs q L m).1
        (a+m) (b+overflows q L m-m) (neutralImage q L a b)
        (iterPairs_admissible q L m ha) (by omega) (by omega) (ih (by omega) hp) hn
      have heq : b+overflows q L m-m-1+clockAt q L m=
          b+(overflows q L m+clockAt q L m)-(m+1) := by omega
      change Band (nextColumns (iterPairs q L m).2 (iterPairs q L m).1)
        (a+m+1) (b+overflows q L m-m-1+clockAt q L m) _ at hh
      rw [heq,hF,show a+m+1=a+(m+1) by omega] at hh
      exact hh

theorem centered_middle (L a b : Nat) (hab : a<b) (hcenter : a+b=L) :
    a≤(L-1)/2 ∧ (L-1)/2<b := by omega

/-- The source's sharper actual nonempty-core hypothesis is enough;
the displayed `b-a>2m` condition is an immediate special case. -/
theorem central_nine_obstruction (q : Nat → Nat) (L a b m : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b 9)
    (hcenter : a+b=L) (hm : 0<m) (hsize : a+2*m<b+overflows q L m) :
    (iterPairs q L m).2 (((iterPairs q L m).1-1)/2)≠9 ∧
      ¬∃ c d, c<d ∧ c+d=(iterPairs q L m).1 ∧ Band (iterPairs q L m).2 c d 9 := by
  have he : carry q a=carry q (L-b) := by rw [show L-b=a by omega]
  obtain ⟨hx,hcore⟩ := neutral_extreme_core q L a b m ha hab hb hr he hm hsize
  have hw := iter_width q L m ha
  have hk := overflows_le q L m ha
  have hinterval : a+m<b+overflows q L m-m := by omega
  have hsum : a+m+(b+overflows q L m-m)=(iterPairs q L m).1 := by omega
  have hmid := centered_middle _ _ _ hinterval hsum
  have hvalue := hcore _ hmid.1 hmid.2
  have hn : (iterPairs q L m).2 (((iterPairs q L m).1-1)/2)≠9 := by omega
  refine ⟨hn,?_⟩
  rintro ⟨c,d,hcd,hc,ht⟩
  have hi := centered_middle _ c d hcd hc
  exact hn (ht _ hi.1 hi.2)

theorem central_nine_fixed_time (q : Nat → Nat) (L a b m : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b 9)
    (hcenter : a+b=L) (hm : 0<m) (hsize : a+2*m<b) :
    ¬∃ c d, c<d ∧ c+d=(iterPairs q L m).1 ∧ Band (iterPairs q L m).2 c d 9 :=
  (central_nine_obstruction q L a b m ha hab hb hr hcenter hm (by omega)).2

/-- No finite exterior restriction or displacement assumption is needed
for an unbounded family of central neutral bands. -/
theorem no_unbounded_central_nine_return (q : Nat → Nat → Nat) (L a b : Nat → Nat)
    (m : Nat) (hm : 0<m) (ha : ∀ j, Admissible (L j) (q j))
    (hb : ∀ j, b j≤L j) (hr : ∀ j, Band (q j) (a j) (b j) 9)
    (hc : ∀ j, a j+b j=L j) (hwide : ∀ B, ∃ j, a j+B<b j)
    (hret : ∀ j, ∃ c d, c<d ∧ c+d=(iterPairs (q j) (L j) m).1 ∧
      Band (iterPairs (q j) (L j) m).2 c d 9) : False := by
  obtain ⟨j,hj⟩ := hwide (2*m)
  exact central_nine_fixed_time (q j) (L j) (a j) (b j) m (ha j)
    (by omega) (hb j) (hr j) (hc j) hm hj (hret j)

/-- A sufficiently wide neutral band returning with bounded endpoint
displacement must have opposite actual entering carries at that phase. -/
theorem nine_return_requires_opposite (q : Nat → Nat) (L a b c d m D : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b 9) (hm : 0<m)
    (ht : Band (iterPairs q L m).2 c d 9) (hl : c≤a+D) (hh : b≤d+D)
    (hsize : a+2*m+2*D<b) : carry q a+carry q (L-b)=1 := by
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-b) (by omega)
  by_cases he : carry q a+carry q (L-b)=1
  · exact he
  · have hsame : carry q a=carry q (L-b) := by omega
    obtain ⟨hext,hcore⟩ := neutral_extreme_core q L a b m ha hab hb hr hsame hm (by omega)
    have h0 := hcore (a+m+D) (by omega) (by omega)
    have h1 := ht (a+m+D) (by omega) (by omega)
    omega

theorem ordinary_central_nine_obstruction (n : Nat) (d q : Nat → Nat) (L a b m : Nat)
    (hcan : Canonical n d L) (hrep : ∀ i, i<L → columnSum d L i=q i)
    (hab : a<b) (hb : b≤L) (hr : Band q a b 9) (hcenter : a+b=L)
    (hm : 0<m) (hsize : a+2*m<b) :
    ∃ e, Canonical (Lychrel196.orbit n m) e (L+overflows q L m) ∧
      columnSum e (L+overflows q L m) ((L+overflows q L m-1)/2)≠9 ∧
      ¬∃ c d, c<d ∧ c+d=L+overflows q L m ∧ Band (columnSum e (L+overflows q L m)) c d 9 := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e,hc,he⟩ := iterPairs_representation n d q L m hcan hrep
  have hw := iter_width q L m ha
  rw [hw] at hc he
  have hobs := central_nine_obstruction q L a b m ha hab hb hr hcenter hm (by omega)
  rw [hw] at hobs
  have hL : 0<L+overflows q L m := by have := ha.1; omega
  have hneq : columnSum e (L+overflows q L m) ((L+overflows q L m-1)/2)≠9 := by
    rw [he _ (by omega)]
    exact hobs.1
  refine ⟨e,hc,hneq,?_⟩
  rintro ⟨c,f,hcf,hcent,hband⟩
  have hmid := centered_middle _ c f hcf hcent
  exact hneq (hband _ hmid.1 hmid.2)

#print axioms PaperBandBudgets.neutral_extreme_core
#print axioms PaperBandBudgets.central_nine_obstruction
#print axioms PaperBandBudgets.central_nine_fixed_time
#print axioms PaperBandBudgets.no_unbounded_central_nine_return
#print axioms PaperBandBudgets.nine_return_requires_opposite
#print axioms PaperBandBudgets.ordinary_central_nine_obstruction

end PaperBandBudgets
