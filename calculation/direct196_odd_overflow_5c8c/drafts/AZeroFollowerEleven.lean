import P196.Direct196Overflow.AZeroSurvivingMiddle

/-!
The remaining follower-eleven tail uses the SAME H -> G -> F history.
The F tail5,9 forces G2,9: the alternate G2,14 contradicts the earlier
H output2 upper bound. The retained H continuation is then11,7 or11,16.
No centre, binary-target, first-hit, or free reflected-port premise is used.
-/
namespace Direct196Overflow.AZeroFollowerEleven
open DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

private theorem five_nine_scalar (u v a b : Nat)
    (hu : u ≤ 18) (hv : v ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (houter : (u + a) / 10 = 0)
    (hnext : (v + b) / 10 = a)
    (hx : 5 = u % 10 + (u + a) % 10)
    (hy : 9 = (v + u / 10) % 10 + (v + b) % 10) :
    u = 2 ∧ a = 1 ∧ b = 1 ∧ (v = 9 ∨ v = 14) := by
  have hu10 : u < 10 := by omega
  have hua10 : u + a < 10 := by omega
  have huquot : u / 10 = 0 := Nat.div_eq_of_lt hu10
  rw [Nat.mod_eq_of_lt hu10,Nat.mod_eq_of_lt hua10] at hx
  have hu2 : u = 2 := by omega
  have ha1 : a = 1 := by omega
  rw [huquot,Nat.add_zero] at hy
  rw [ha1] at hnext
  by_cases hvsmall : v < 10
  · have hv9 : v = 9 := by omega
    have hb1 : b = 1 := by omega
    exact ⟨hu2,ha1,hb1,Or.inl hv9⟩
  · have hvquot : v / 10 = 1 := by omega
    have hm := Nat.mod_add_div v 10
    have hm' := Nat.mod_add_div (v + b) 10
    rw [hvquot] at hm
    rw [hnext] at hm'
    have hv14 : v = 14 := by omega
    have hb1 : b = 1 := by omega
    exact ⟨hu2,ha1,hb1,Or.inr hv14⟩

/-- Every selected coefficient and carry is evaluated on its original row.
The H alternative is correlated with its actual reflected carry. -/
theorem same_eleven_tail_source_cases (h g f : Nat → Nat) (K L i : Nat)
    (hah : Admissible K h) (hag : Admissible L g)
    (hwidth : K + 1 = L) (hi : 1 ≤ i) (hfit : i + 1 < K)
    (hch : DecimalDigits.carry h K = 1)
    (hcg : DecimalDigits.carry g L = 0)
    (hhg : ∀ j, j < L → nextColumns h K j = g j)
    (hgf : ∀ j, j < L → nextColumns g L j = f j)
    (hhprev : h (i - 1) = 9)
    (hhlo : DecimalDigits.carry h i = 1)
    (hgzero : g (i - 1) = 0) (hfzero : f (i - 1) = 0)
    (hA : f i = 5) (hB : f (i + 1) = 9) :
    g i = 2 ∧ g (i + 1) = 9 ∧
      DecimalDigits.carry g i = 0 ∧
      DecimalDigits.carry g (i + 1) = 0 ∧
      DecimalDigits.carry g (i + 2) = 0 ∧
      DecimalDigits.carry g (L - i) = 0 ∧
      DecimalDigits.carry g (L - 1 - i) = 1 ∧
      DecimalDigits.carry g (L - 1 - (i + 1)) = 1 ∧
      h i = 11 ∧
      ((h (i + 1) = 7 ∧ DecimalDigits.carry h (K - (i + 1)) = 0) ∨
       (h (i + 1) = 16 ∧ DecimalDigits.carry h (K - (i + 1)) = 1)) := by
  have hlow : DecimalDigits.carry g i = 0 := by
    have hb := carry_bounded g L hag.2.2.1 (i - 1) (by omega)
    have hh : DecimalDigits.carry g ((i - 1) + 1) = 0 := by
      change (g (i - 1) + DecimalDigits.carry g (i - 1)) / 10 = 0
      rw [hgzero]
      omega
    simpa only [show i - 1 + 1 = i by omega] using hh
  have hhigh : DecimalDigits.carry g (L - i) = 0 := by
    have he := folded_emission_no_overflow g L (i - 1)
      (by omega) hag.2.2.2.1 hcg
    rw [hgf (i - 1) (by omega),hfzero,hgzero,
      show L - 1 - (i - 1) = L - i by omega] at he
    have hl := carry_bounded g L hag.2.2.1 (i - 1) (by omega)
    have hh := carry_bounded g L hag.2.2.1 (L - i) (by omega)
    omega
  have ht := folded_carry_transition g L i (by omega) hag.2.2.2.1
  have ht' := folded_carry_transition g L (i + 1) (by omega) hag.2.2.2.1
  have hlownext : DecimalDigits.carry g (i + 1) = g i / 10 := by
    simpa only [hlow,Nat.add_zero] using ht.1
  have houter : (g i + DecimalDigits.carry g (L - 1 - i)) / 10 = 0 := by
    rw [hhigh] at ht
    exact ht.2.symm
  have hnext :
      (g (i + 1) + DecimalDigits.carry g (L - 1 - (i + 1))) / 10 =
        DecimalDigits.carry g (L - 1 - i) := by
    simpa only [show L - (i + 1) = L - 1 - i by omega] using ht'.2.symm
  have heA := folded_emission_no_overflow g L i (by omega) hag.2.2.2.1 hcg
  rw [hgf i (by omega),hA,hlow,Nat.add_zero] at heA
  have heB := folded_emission_no_overflow g L (i + 1) (by omega) hag.2.2.2.1 hcg
  rw [hgf (i + 1) (by omega),hB,hlownext] at heB
  obtain ⟨hgi,hmid,hinner,hv⟩ := five_nine_scalar
    (g i) (g (i + 1)) (DecimalDigits.carry g (L - 1 - i))
    (DecimalDigits.carry g (L - 1 - (i + 1)))
    (hag.2.2.1 i (by omega)) (hag.2.2.1 (i + 1) (by omega))
    (carry_bounded g L hag.2.2.1 _ (by omega))
    (carry_bounded g L hag.2.2.1 _ (by omega))
    houter hnext heA heB
  have hout : nextColumns h K i = 2 := (hhg i (by omega)).trans hgi
  have hbound := (AZeroEarlierMiddle.overflow_two_next_bound
    h K i hah hi hfit hch hhprev hhlo hout).2
  rw [hhg (i + 1) (by omega)] at hbound
  have hgnext : g (i + 1) = 9 := by rcases hv with hv | hv <;> omega
  have hlownext0 : DecimalDigits.carry g (i + 1) = 0 := by
    simpa only [hgi,Nat.reduceDiv] using hlownext
  have hlownext' : DecimalDigits.carry g (i + 2) = 0 := by
    have hx := ht'.1
    rw [hgnext,hlownext0] at hx
    simpa only [show i + 1 + 1 = i + 2 by omega,Nat.add_zero,Nat.reduceDiv] using hx
  have houtnext : nextColumns h K (i + 1) = 9 :=
    (hhg (i + 1) (by omega)).trans hgnext
  have hhsource := AZeroSurvivingMiddle.overflow_two_nine_source_cases
    h K i hah hi hfit hch hhprev hhlo hout houtnext
  exact ⟨hgi,hgnext,hlow,hlownext0,hlownext',hhigh,hmid,hinner,hhsource⟩

#print axioms same_eleven_tail_source_cases
end Direct196Overflow.AZeroFollowerEleven
