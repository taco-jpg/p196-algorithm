import P196.Foundations.LychrelDigitSums

/-! A pointwise Q-nine carry profile and a strictly local boundary-seeded control.
The displayed finite block is not a whole admissible word or an actual196 orbit.
The separate predecessor theorem excludes its first three U coefficients under
the specified SAME-row growth data. No global center obstruction is asserted. -/
namespace P196.Direct196Nongrowth.QNineCarryLocalControl
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem nine_scalar
    (x l b n a : Nat) (hx : x≤18) (hl : l≤1) (ha : a≤1)
    (hn : n=(x+l)/10) (hb : b=(x+a)/10)
    (he : 9+10*(n+b)=2*x+l+a) :
    (x=4 ∧ l+a=1 ∧ n=0 ∧ b=0) ∨
    (x=9 ∧ l+a=1 ∧ n=l ∧ b=a) ∨
    (x=14 ∧ l+a=1 ∧ n=1 ∧ b=1) := by
  by_cases hx9 : x=9
  · have hn' : n=l := by omega
    have hb' : b=a := by omega
    right
    left
    omega
  · by_cases hx8 : x≤8
    · have hn' : n=0 := by omega
      have hb' : b=0 := by omega
      left
      omega
    · have hx10 : 10≤x := by omega
      have hn' : n=1 := by omega
      have hb' : b=1 := by omega
      right
      right
      omega

theorem nongrowth_nine_carry_profile
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi : i<L) (hz : carry q L=0) (h9 : nextColumns q L i=9) :
    (q i=4 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=0 ∧ carry q (L-i)=0) ∨
    (q i=9 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=carry q i ∧ carry q (L-i)=carry q (L-(i+1))) ∨
    (q i=14 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=1 ∧ carry q (L-i)=1) := by
  have he := nongrowth_equation q L i hq hi hz
  rw [h9] at he
  have hLow := carry_bounded q L hq.2.2.1 i (by omega)
  have hBack := carry_bounded q L hq.2.2.1 (L-(i+1)) (by omega)
  have hLowStep : carry q (i+1)=(q i+carry q i)/10 := rfl
  have hBackStep : carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
    have hIndex : L-i=L-(i+1)+1 := by omega
    have hMirrorIndex : L-1-i=L-(i+1) := by omega
    have hMirror := hq.2.2.2.1 i hi
    rw [hMirrorIndex] at hMirror
    rw [hIndex]
    change (q (L-(i+1))+carry q (L-(i+1)))/10 =
      (q i+carry q (L-(i+1)))/10
    rw [hMirror]
  exact nine_scalar (q i) (carry q i) (carry q (L-i))
    (carry q (i+1)) (carry q (L-(i+1)))
    (hq.2.2.1 i hi) hLow hBack hLowStep hBackStep he

def NGCell (x y l b n a : Nat) : Prop :=
  x≤18 ∧ y≤18 ∧ l≤1 ∧ b≤1 ∧ n≤1 ∧ a≤1 ∧
  n=(x+l)/10 ∧ b=(x+a)/10 ∧ y+10*(n+b)=2*x+l+a

def TripleCell
    (u t r q ul ub tl tb rl rb un eta tn theta rn phi : Nat) : Prop :=
  NGCell u t ul ub un eta ∧ NGCell t r tl tb tn theta ∧
  NGCell r q rl rb rn phi

theorem fixed_local_symmetric_control :
    TripleCell 12 4 9 9 0 1 1 0 0 1 1 0 0 0 0 1 ∧
    TripleCell 3 7 14 9 1 0 0 0 0 1 0 0 0 0 1 1 ∧
    TripleCell 3 7 14 9 0 0 0 0 1 1 0 1 0 0 1 0 ∧
    TripleCell 12 4 9 9 0 1 0 0 1 0 1 0 0 1 1 0 ∧
    TripleCell 6 14 9 9 1 0 0 1 1 0 0 1 1 1 1 0 ∧
    TripleCell 17 14 9 9 0 1 1 1 1 0 1 0 1 0 1 0 ∧
    TripleCell 0 1 4 9 1 0 1 0 1 0 0 0 0 1 0 0 ∧
    TripleCell 6 12 5 10 0 0 0 1 0 0 0 0 1 1 0 0 ∧
    TripleCell 6 12 5 10 0 0 1 1 0 0 0 0 1 0 0 0 ∧
    TripleCell 0 1 4 9 0 0 1 0 0 0 0 1 0 1 0 1 ∧
    TripleCell 17 14 9 9 0 1 0 1 0 1 1 0 1 1 0 1 ∧
    TripleCell 6 14 9 9 1 0 1 1 0 1 0 1 1 0 0 1 ∧
    TripleCell 12 4 9 9 0 1 1 0 0 1 1 0 0 0 0 1 ∧
    TripleCell 3 7 14 9 1 0 0 0 0 1 0 0 0 0 1 1 ∧
    TripleCell 3 7 14 9 0 0 0 0 1 1 0 1 0 0 1 0 ∧
    TripleCell 12 4 9 9 0 1 0 0 1 0 1 0 0 1 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold TripleCell <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    unfold NGCell <;>
    decide

private theorem growth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hg : carry q L = 1) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-(i-1))) =
      q i+q (i-1)+carry q i+carry q (L-i) := by
  have he := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem growth_digit_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*carry q (L-(i-1)) =
      output q i+q (i-1)+carry q (L-i) := by
  have he := growth_equation q L i hq hi0 hi hg
  have hm : output q i+10*carry q (i+1)=q i+carry q i := by
    change (q i+carry q i)%10+10*((q i+carry q i)/10)=q i+carry q i
    omega
  omega

private theorem reflected_carry (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L) :
    carry q (L-i)=(q i+carry q (L-(i+1)))/10 := by
  have hIndex : L-i=L-(i+1)+1 := by omega
  have hMirrorIndex : L-1-i=L-(i+1) := by omega
  have hMirror := hq.2.2.2.1 i hi
  rw [hMirrorIndex] at hMirror
  rw [hIndex]
  change (q (L-(i+1))+carry q (L-(i+1)))/10 =
    (q i+carry q (L-(i+1)))/10
  rw [hMirror]

private theorem incoming_scalar_exclusion
    (e14 e15 l15 b14 b15 b16 o16 : Nat)
    (he14 : e14≤13) (he15 : e15≤18)
    (hb14 : b14≤1) (hb15 : b15≤1)
    (hl15 : l15=e14/10) (hB14 : b14=(e14+b15)/10)
    (h14 : 12=e14%10+8+b14)
    (h15 : 3+10*b14=(e15+l15)%10+e14+b15)
    (h16 : 3+10*b15=o16+e15+b16) : False := by
  have hCases : b14=0 ∨ b14=1 := by omega
  rcases hCases with hZero | hOne
  · have hE14 : e14=4 := by omega
    omega
  · have hE14 : e14=13 := by omega
    have hL15 : l15=1 := by omega
    have hB15 : b15=0 := by omega
    have hE15 : e15=9 := by omega
    omega

theorem same_growth_predecessor_excludes_12_3_3
    (e : Nat → Nat) (E : Nat) (he : Admissible E e)
    (hroom : 17≤E) (hg : carry e E=1)
    (he13 : e 13=8) (hLow14 : carry e 14=0)
    (hBack13 : carry e (E-13)=0) (he14 : e 14≤13)
    (hU14 : nextColumns e E 14=12)
    (hU15 : nextColumns e E 15=3)
    (hU16 : nextColumns e E 16=3) : False := by
  have h14 := growth_digit_equation e E 14 he (by omega) (by omega) hg
  have h15 := growth_digit_equation e E 15 he (by omega) (by omega) hg
  have h16 := growth_digit_equation e E 16 he (by omega) (by omega) hg
  have hLow15 : carry e 15=e 14/10 := by
    change (e 14+carry e 14)/10=e 14/10
    rw [hLow14]
    simp only [Nat.add_zero]
  have hRef14 := reflected_carry e E 14 he (by omega)
  have hB14 := carry_bounded e E he.2.2.1 (E-14) (by omega)
  have hB15 := carry_bounded e E he.2.2.1 (E-15) (by omega)
  have hE15 := he.2.2.1 15 (by omega)
  change nextColumns e E 14+10*carry e (E-13) =
    output e 14+e 13+carry e (E-14) at h14
  change nextColumns e E 15+10*carry e (E-14) =
    output e 15+e 14+carry e (E-15) at h15
  change nextColumns e E 16+10*carry e (E-15) =
    output e 16+e 15+carry e (E-16) at h16
  rw [hU14,hBack13,he13] at h14
  rw [hU15] at h15
  rw [hU16] at h16
  have h14' : 12=e 14%10+8+carry e (E-14) := by
    change 12+10*0=(e 14+carry e 14)%10+8+carry e (E-14) at h14
    rw [hLow14] at h14
    simpa only [Nat.add_zero,Nat.mul_zero] using h14
  change 3+10*carry e (E-14) =
    (e 15+carry e 15)%10+e 14+carry e (E-15) at h15
  exact incoming_scalar_exclusion (e 14) (e 15) (carry e 15)
    (carry e (E-14)) (carry e (E-15)) (carry e (E-16)) (output e 16)
    he14 hE15 hB14 hB15 hLow15 hRef14 h14' h15 h16

end P196.Direct196Nongrowth.QNineCarryLocalControl

#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.nongrowth_nine_carry_profile
#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.fixed_local_symmetric_control
#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.same_growth_predecessor_excludes_12_3_3
