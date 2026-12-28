import P196.Actual196ThreeElevenPredecessor
import P196.Direct196Overflow.ForwardPrefix

/-! Genuine older history behind the retained tag-two [14,7] branch.
The five local interface helpers are exact attributed copies from
Actual196FourteenBackwardSelector. The pure zero_even helper is an exact
attributed copy from Actual196SixteenTenPredecessor.
W3 is used only on the complete canonical source row. -/

namespace Actual196TwelveSixThreeBackward

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

private theorem one_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 = q 0 + 1 ∧
      nextColumns q L 1 + 10 * (DecimalDigits.carry q 2 + 1) =
        q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 1)) =
        q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) := by
  have h0 := next_column_overflow_outer q L ha.1 hg
  have h1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  have h2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 1 + 1 = L by omega,hg] at h1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 2 + 1 = L - 1 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem member_not_word (q : Nat → Nat) (w : List Nat)
    (hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3))
    (hn : Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode w) = none) :
    wordPrefix q 3 ≠ w := by
  intro hp
  unfold Agent124.Forward.Mem at hm
  rw [hp,hn] at hm
  exact Bool.false_ne_true hm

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

private theorem no_six_four (z : Fin 19) :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [6,4,z.val]) = none := by
  have h : ∀ a : Fin 19,
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [6,4,a.val]) = none := by
    decide +kernel
  exact h z

private theorem overflow_twelve_impossible (a c : Nat)
    (hc : c=a/10) (he : 12+10*c=a+1) : False := by
  have hr : a%10<10 := Nat.mod_lt a (by decide)
  have hs := Nat.mod_add_div a 10
  rw [← hc] at hs
  omega

private theorem middle_twelve_zero (u a c r : Nat)
    (hu : u=8 ∨ u=17) (hr : r≤1)
    (hc : c=a/10) (hb : 0=(a+r)/10)
    (he : u+10*c=2*a+r) :
    a=4 ∨ a=8 := by
  have ha : a<10 := by omega
  have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt ha)
  rcases hu with h8 | h17
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem outer_six_one (a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hg : (a+r)/10=1)
    (he : 6+10*c=a+1) :
    a=15 := by
  have hcases : c=0 ∨ c=1 := by rw [hc]; omega
  rcases hcases with h0 | h1 <;> omega

private theorem outer_three_zero (a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (_hg : (a+r)/10=0)
    (he : 3+10*c=2*a+r) :
    a=1 ∧ c=0 ∧ r=1 := by
  have ha : a<10 := by omega
  have hc0 : c=0 := hc.trans (Nat.div_eq_of_lt ha)
  exact ⟨by omega,hc0,by omega⟩

private theorem outer_three_one (a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hg : (a+r)/10=1)
    (he : 3+10*c=a+1) :
    a=12 := by
  have hcases : c=0 ∨ c=1 := by rw [hc]; omega
  rcases hcases with h0 | h1 <;> omega

private theorem middle_four_zero (a c r : Nat)
    (hr : r≤1) (hc : c=a/10) (hb : 1=(a+r)/10)
    (he : 4+10*(c+1)=2*a+r) :
    a=12 := by
  have hcases : c=0 ∨ c=1 := by omega
  rcases hcases with h0 | h1 <;> omega

private theorem twelve_source_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : nextColumns q L 0=12 ∧
      (nextColumns q L 1=8 ∨ nextColumns q L 1=17)) :
    carry q L=0 ∧ q 0=6 ∧ (q 1=4 ∨ q 1=8) := by
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hcL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  by_cases hg : carry q L=0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h06,hc10,hr10⟩ :=
      zero_even 6 (q 0) (carry q 1) (carry q (L-1))
        hrb1 hl1 (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr10] at hr1
    simp only [hr10,hc10,Nat.add_zero] at he1
    have hmiddle := middle_twelve_zero (nextColumns q L 1) (q 1)
      (carry q 2) (carry q (L-2)) hp.2 hrb2 hl2 hr1 he1
    exact ⟨hg,h06,hmiddle⟩
  · have hg1 : carry q L=1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg1
    rw [hp.1] at he
    exact False.elim (overflow_twelve_impossible (q 0) (carry q 1) hl1 he)

private theorem six_eight_source_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : nextColumns q L 0=6 ∧ nextColumns q L 1=8) :
    (carry q L=0 ∧ q 0=3 ∧ q 1=4) ∨
      (carry q L=1 ∧ q 0=15) := by
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hcL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  by_cases hg : carry q L=0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h03,hc10,hr10⟩ :=
      zero_even 3 (q 0) (carry q 1) (carry q (L-1))
        hrb1 hl1 (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr10] at hr1
    simp only [hp.2,hr10,hc10,Nat.add_zero] at he1
    obtain ⟨h14,_hc20,_hr20⟩ :=
      zero_even 4 (q 1) (carry q 2) (carry q (L-2))
        hrb2 hl2 hr1.symm he1
    exact Or.inl ⟨hg,h03,h14⟩
  · have hg1 : carry q L=1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg1
    rw [hp.1] at he
    have h015 := outer_six_one (q 0) (carry q 1) (carry q (L-1))
      hrb1 hl1 (hr0.symm.trans hg1) he
    exact Or.inr ⟨hg1,h015⟩

private theorem three_four_source_cases (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : nextColumns q L 0=3 ∧ nextColumns q L 1=4) :
    (carry q L=0 ∧ q 0=1 ∧ q 1=12) ∨
      (carry q L=1 ∧ q 0=12) := by
  obtain ⟨hl1,hl2,_hl3,hr0,hr1,_hr2⟩ := actual_ports q L ha hL
  have hcL := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hrb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hrb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  by_cases hg : carry q L=0
  · obtain ⟨he0,he1,_he2⟩ := zero_emissions q L ha hL hg
    rw [hp.1] at he0
    obtain ⟨h01,hc10,hr11⟩ :=
      outer_three_zero (q 0) (carry q 1) (carry q (L-1))
        hrb1 hl1 (hr0.symm.trans hg) he0
    rw [hc10,Nat.add_zero] at hl2
    rw [hr11] at hr1
    simp only [hp.2,hr11,hc10,Nat.add_zero] at he1
    have h112 := middle_four_zero (q 1) (carry q 2) (carry q (L-2))
      hrb2 hl2 hr1 he1
    exact Or.inl ⟨hg,h01,h112⟩
  · have hg1 : carry q L=1 := by omega
    have he := next_column_overflow_outer q L ha.1 hg1
    rw [hp.1] at he
    have h012 := outer_three_one (q 0) (carry q 1) (carry q (L-1))
      hrb1 hl1 (hr0.symm.trans hg1) he
    exact Or.inr ⟨hg1,h012⟩

/-- W3 on the same complete predecessor removes its [6,4] option. -/
theorem actual_twelve_before (t L : Nat) (d : Nat → Nat)
    (ht : 101≤t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=12 ∧
      (columnSum d L 1=8 ∨ columnSum d L 1=17)) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      carry (columnSum e L) L=0 ∧
      columnSum e L 0=6 ∧ columnSum e L 1=8 ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3≤K := by omega
  have hn : nextColumns q K 0=12 ∧
      (nextColumns q K 1=8 ∨ nextColumns q K 1=17) := by
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  obtain ⟨hg,h06,hcases⟩ := twelve_source_cases q K ha hK hn
  have hKL : K=L := by simpa only [nextWidth,hg,if_true] using hW
  subst K
  have hm : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) :=
    (ForwardPrefix.late_prefix_mem (t-1) L e he (by omega)).2
  have h18 := ha.2.2.1 2 (by omega)
  have h08 : q 1=8 := by
    rcases hcases with h4 | h8
    · have hnone :
          Agent124.CodeCert.lookupC Agent124.FwdW3.fset
            (SevenColumn.Certificate.wordCode [6,4,q 2]) = none :=
        no_six_four ⟨q 2,by omega⟩
      have hbad := member_not_word q [6,4,q 2] hm hnone
      exact False.elim (hbad (by rw [prefix_three,h06,h4]))
    · exact h8
  exact ⟨e,he,hg,h06,h08,hcols⟩

/-- The supplied [6,8] row retains its own canonical predecessor,
including the branch-dependent width and full forward link. -/
theorem actual_six_eight_before (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=6 ∧ columnSum d L 1=8) :
    ∃ e : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t-1)) e K ∧
      ((K=L ∧ carry (columnSum e K) K=0 ∧
          columnSum e K 0=3 ∧ columnSum e K 1=4) ∨
        (K+1=L ∧ carry (columnSum e K) K=1 ∧ columnSum e K 0=15)) ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3≤K := by omega
  have hn : nextColumns q K 0=6 ∧ nextColumns q K 1=8 := by
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  rcases six_eight_source_cases q K ha hK hn with
    ⟨hg,h03,h14⟩ | ⟨hg,h015⟩
  · have hKL : K=L := by simpa only [nextWidth,hg,if_true] using hW
    exact ⟨e,K,he,Or.inl ⟨hKL,hg,h03,h14⟩,hcols⟩
  · have hKL : K+1=L := by
      simpa only [nextWidth,hg,show (1:Nat)≠0 by decide,if_false] using hW
    exact ⟨e,K,he,Or.inr ⟨hKL,hg,h015⟩,hcols⟩

/-- A genuine earlier image rules out the [1,12] alternative. -/
theorem actual_three_four_before (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 4≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : columnSum d L 0=3 ∧ columnSum d L 1=4) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e (L-1) ∧
      carry (columnSum e (L-1)) (L-1)=1 ∧
      columnSum e (L-1) 0=12 ∧
      (∀ i, i<L →
        nextColumns (columnSum e (L-1)) (L-1) i=columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K=L at hW
  change (∀ i, i<L → nextColumns q K i=columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3≤K := by omega
  have hn : nextColumns q K 0=3 ∧ nextColumns q K 1=4 := by
    rw [hcols 0 (by omega),hcols 1 (by omega)]
    exact hp
  rcases three_four_source_cases q K ha hK hn with
    ⟨hg,h01,h112⟩ | ⟨hg,h012⟩
  · have hKL : K=L := by simpa only [nextWidth,hg,if_true] using hW
    subst K
    obtain ⟨f,J,hf,hWf,hfcols⟩ :=
      ZeroGapASecondActual.previous_columns (t-1) L e (by omega) he
    let p := columnSum f J
    change nextWidth p J=L at hWf
    change (∀ i, i<L → nextColumns p J i=columnSum e L i) at hfcols
    have hfa : Admissible J p := canonical_admissible _ _ _ hf
    have hmaxf := Agent124.PrefixK.nextWidth_le_succ p J
    have hJ : 2≤J := by omega
    have hhead : nextColumns p J 0=1 := by
      rw [hfcols 0 (by omega)]
      exact h01
    have hbound :=
      Actual196ThreeElevenPredecessor.one_source_second_le_ten p J hfa hJ hhead
    rw [hfcols 1 (by omega)] at hbound
    change columnSum e L 1=12 at h112
    omega
  · have hwidth : K+1=L := by
      simpa only [nextWidth,hg,show (1:Nat)≠0 by decide,if_false] using hW
    have hKL : K=L-1 := by omega
    subst K
    exact ⟨e,he,hg,h012,hcols⟩

#print axioms actual_twelve_before
#print axioms actual_six_eight_before
#print axioms actual_three_four_before

end Actual196TwelveSixThreeBackward
