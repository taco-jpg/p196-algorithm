import P196.Actual196HeadEighteenFirstCaseNinthScalar
import P196.Actual196CommonSourceHeadEighteenSelectedPorts
import P196.Actual196TenTwoFourCommonSixteenNineCoupling

/-!
SAME r->q->j->i ninth-column coupling for the retained first port case.
The target-value restriction is explicit here and is supplied by the complete
positive original-word frame in the actual-history consumer.
The two folded-column utilities are exact attributed copies from the current
head18 growing-frame source. No predecessor enumeration is performed.
-/
namespace Actual196HeadEighteenFirstCaseNinthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196CommonSourceHeadEighteenSelectedPorts
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196HeadEighteenFirstCaseNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem first_case_ninth_reflection_width
    (R : Nat) (r : Nat → Nat) (ha : Admissible R r)
    (hR : 15≤R) (hr7 : r 7=9) (hr8lo : 3≤r 8) (hr8hi : r 8≤7) :
    17≤R ∧ (R=17 → r 8=4 ∨ r 8=6) := by
  have hwide : 17≤R := by
    by_cases hlarge : 17≤R
    · exact hlarge
    · have hcases : R=15 ∨ R=16 := by omega
      rcases hcases with rfl | rfl
      · have hc := ha.2.2.2.2 7 (by decide) (by decide)
        rw [hr7] at hc
        omega
      · have hs := ha.2.2.2.1 7 (by decide)
        change r 7=r 8 at hs
        omega
  have hcenter : R=17 → r 8=4 ∨ r 8=6 := by
    intro h
    subst R
    have hc := ha.2.2.2.2 8 (by decide) (by decide)
    omega
  exact ⟨hwide,hcenter⟩

theorem head_eighteen_first_case_positive_ninth
    (R K L M c d a b x y z v w nr e f g o u : Nat)
    (r q j i : Nat → Nat)
    (hports : HeadEighteenSelectedEightFrame R K c d r q x y z v w nr e f g o u)
    (hR : 15≤R)
    (hqframe : CommonGrowingEightFrame K q a b c d e f g)
    (hj : Admissible L j) (hKL : K+1=L) (hLM : L+1=M)
    (hqg : DecimalDigits.carry q K=1)
    (hqj : ∀ k, k<L → nextColumns q K k=j k)
    (hjg : DecimalDigits.carry j L=1)
    (hji : ∀ k, k<M → nextColumns j L k=i k)
    (hj7 : j 7=10) (hjlo8 : DecimalDigits.carry j 8=1)
    (hvalues : i 8=1 ∨ i 8=2 ∨ i 8=3 ∨ i 8=4 ∨ i 8=9)
    (hc : c=0) (hd : d=0) (hf : f=0) :
    17≤R ∧ 3≤r 8 ∧ r 8≤7 ∧ q 8=r 8+10 ∧ j 8=r 8+5 ∧
    ((r 8=3 ∧ DecimalDigits.carry j (L-8)=0 ∧ i 8=9) ∨
     (r 8=4 ∧ DecimalDigits.carry j (L-8)=1 ∧ i 8=1) ∨
     (5≤r 8 ∧ r 8≤7 ∧ DecimalDigits.carry j (L-8)=1 ∧ i 8+3=r 8)) ∧
    (R=17 → r 8=4 ∨ r 8=6) := by
  have _hd_preserved := hd
  have hRK := hports.previous.width_step
  have hr := hports.previous.source_admissible
  have hq := hports.target_admissible
  have hfirst : r 7=9 ∧ DecimalDigits.carry r 8=1 ∧ u=0 ∧ g=1 := by
    rcases hports.alternatives with h | h | h | h | h <;> omega
  have hrback : DecimalDigits.carry r (R-8)=0 :=
    hports.source_reverse_eight.trans hfirst.2.2.1
  have hrReverse := reverse_frame r R 8 hr (by omega)
  change SevenColumn.carry (r 8) (DecimalDigits.carry r (R-9))=
    DecimalDigits.carry r (R-8) at hrReverse
  rw [hrback] at hrReverse
  have hrq := growing_emission r R 8 hr (by omega) (by decide) hports.previous.growing
  change nextColumns r R 8=
    SevenColumn.lowDigit (r 8) (DecimalDigits.carry r 8)+
    SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (R-8)) at hrq
  rw [hports.previous.columns 8 (by omega),hfirst.1,hfirst.2.1,hrback] at hrq
  change q 8=SevenColumn.lowDigit (r 8) 1+9 at hrq
  have hqj8 := growing_emission q K 8 hq (by omega) (by decide) hqg
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (K-8)) at hqj8
  rw [hqj 8 (by omega),hqframe.lower_eight,hports.target_seven,
    hports.target_reverse_eight,hfirst.2.2.2,hf] at hqj8
  change j 8=SevenColumn.lowDigit (q 8) 0+5 at hqj8
  let k := DecimalDigits.carry j (L-8)
  let m := DecimalDigits.carry j (L-9)
  have hk : k<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-8) (Nat.sub_le L 8)
    dsimp [k]
    omega
  have hm : m<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-9) (Nat.sub_le L 9)
    dsimp [m]
    omega
  have hjReverse := reverse_frame j L 8 hj (by omega)
  change SevenColumn.carry (j 8) m=k at hjReverse
  have hji8 := growing_emission j L 8 hj (by omega) (by decide) hjg
  change nextColumns j L 8=
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) k at hji8
  rw [hji 8 (by omega),hjlo8,hj7] at hji8
  have hten : SevenColumn.lowDigit 10 k=k := by
    unfold SevenColumn.lowDigit
    omega
  rw [hten] at hji8
  obtain ⟨hlo,hhi,hq8,hj8,hcases⟩ :=
    first_case_positive_ninth_bounds (r 8) (q 8) (j 8) (i 8) k m
      (DecimalDigits.carry r (R-9)) hm hrReverse hrq hqj8 hji8 hjReverse hvalues
  obtain ⟨hR17,hcenter⟩ :=
    first_case_ninth_reflection_width R r hr hR hfirst.1 hlo hhi
  exact ⟨hR17,hlo,hhi,hq8,hj8,hcases,hcenter⟩

#print axioms head_eighteen_first_case_positive_ninth

end Actual196HeadEighteenFirstCaseNinthCoupling
