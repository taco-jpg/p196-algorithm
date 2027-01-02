import P196.DigitCarry.Flux.CentreBoundaryFlux.Algebra
import P196.DigitCarry.Flux.MovingCorridorFlux.Physical

/-! All four physical midpoint cases. Every carry is computed by `norm`
on the actual coefficient prefix; the ordinary-digit endpoint derives
the coefficient symmetry, binary overflow, and successor digits. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

def halfLength (P : List Nat) : Nat := (P.length + 1) / 2
def overflow (b : Nat) (P : List Nat) : Nat := (norm b P 0).2
def outputDigit (b : Nat) (P : List Nat) (i : Nat) : Int := gv (normalizedDigits b P) i
def descendingCarry (b : Nat) (P : List Nat) (i : Nat) : Int :=
  carryAt b P 0 (P.length - 1 - i)

def lowerBoundary (b : Nat) (P : List Nat) (L : Nat) : Int :=
  (b : Int)^L * (if overflow b P = 0 then
    lowCarryField b P L - (b : Int)*highCarryField b P L else
    coeffField P (L-1) + lowCarryField b P L - (b : Int)*highCarryField b P (L-1))

def midpointBoundary (b : Nat) (P : List Nat) : Int :=
  let h := halfLength P
  (b : Int)^(h-1) * (if P.length % 2 = 0 then
    if overflow b P = 0 then (1-(b : Int))*lowCarryField b P h
    else (b : Int)*outputDigit b P h
  else if overflow b P = 0 then
    lowCarryField b P (h-1) - (b : Int)*lowCarryField b P h
  else -(b : Int)*coeffField P (h-1) + (1-(b : Int))*lowCarryField b P h)

theorem lower_boundary_source (b : Nat) (P : List Nat) (L : Nat) (hL : 2 ≤ L) :
    lowerBoundary b P L = (b : Int)^L * (if overflow b P = 0 then
      lowCarryField b P L - (b : Int)*descendingCarry b P (L-1) else
      coeffField P (L-1) + lowCarryField b P L - (b : Int)*descendingCarry b P (L-2)) := by
  have h0 : P.length - 1 - (L-1) = P.length - L := by omega
  have h1 : P.length - 1 - (L-2) = P.length - (L-1) := by omega
  simp only [lowerBoundary, descendingCarry, highCarryField, h0, h1]

theorem half_even (P : List Nat) (he : P.length % 2 = 0) :
    P.length = 2 * halfLength P := by unfold halfLength; omega

theorem half_odd (P : List Nat) (he : P.length % 2 ≠ 0) :
    P.length + 1 = 2 * halfLength P := by unfold halfLength; omega

theorem next_half_length (b : Nat) (P : List Nat) (hg : overflow b P ≤ 1) :
    halfLength (pairs (normalizedDigits b P)) = (P.length + overflow b P + 1) / 2 := by
  rw [halfLength, length_pairs, normalizedDigits_length b P hg]
  rfl

theorem actual_zero_window (b : Nat) (P : List Nat) (hsym : P.reverse = P)
    (hg : overflow b P = 0) (L H : Nat) (hLH : L ≤ H) (hH : 0 < H)
    (hwidth : H ≤ P.length) :
    Cong (modulus b) (weightedWindow b (nextCoeffField b P) L H)
      (2*weightedWindow b (coeffField P) L H + lowerBoundary b P L +
        (b : Int)^(H-1)*(-(b : Int)*lowCarryField b P H+highCarryField b P H)) := by
  have hbound : (norm b P 0).2 ≤ 1 := by change overflow b P ≤ 1; omega
  have ht := weighted_zero_window b (coeffField P) (lowCarryField b P)
    (highCarryField b P) (nextCoeffField b P) L H hLH hH (by
      intro i hiL hiH
      have hi : i + (norm b P 0).2 < P.length := by change i + overflow b P < P.length; omega
      have he := physical_column b P hsym hbound i hi
      have hg' : (norm b P 0).2 = 0 := hg
      simp only [hg', Nat.add_zero] at he
      omega)
  simpa only [lowerBoundary, hg, if_true] using ht

theorem actual_one_window (b : Nat) (P : List Nat) (hsym : P.reverse = P)
    (hg : overflow b P = 1) (L H : Nat) (hLH : L ≤ H) (hL : 0 < L)
    (hwidth : H ≤ P.length) :
    Cong (modulus b) (weightedWindow b (nextCoeffField b P) L H)
      (((b : Int)+1)*weightedWindow b (coeffField P) L H + lowerBoundary b P L +
        (b : Int)^(H-1)*(-(b : Int)*coeffField P (H-1)-(b : Int)*lowCarryField b P H+
          highCarryField b P (H-1))) := by
  have hbound : (norm b P 0).2 ≤ 1 := by change overflow b P ≤ 1; omega
  have ht := weighted_one_window b (coeffField P) (lowCarryField b P)
    (highCarryField b P) (nextCoeffField b P) L H hLH hL (by
      intro i hiL hiH
      have hi : i-1 + (norm b P 0).2 < P.length := by change i-1 + overflow b P < P.length; omega
      have he := physical_column b P hsym hbound (i-1) hi
      have hg' : (norm b P 0).2 = 1 := hg
      have hi1 : i-1+1=i := by omega
      simpa only [hg', hi1] using he)
  simpa only [lowerBoundary, hg, Nat.one_ne_zero, if_false] using ht

theorem even_new_midpoint (b : Nat) (P : List Nat) (he : P.length % 2 = 0)
    (hg : overflow b P = 1) (hh : 0 < halfLength P) :
    nextCoeffField b P (halfLength P) = 2 * outputDigit b P (halfLength P) := by
  have _ := hh
  have hn := half_even P he
  have hbound : (norm b P 0).2 ≤ 1 := by change overflow b P ≤ 1; omega
  have hlen := normalizedDigits_length b P hbound
  change (normalizedDigits b P).length = P.length + overflow b P at hlen
  rw [hg] at hlen
  have hi : halfLength P < (normalizedDigits b P).length := by omega
  have hm : (normalizedDigits b P).length - 1 - halfLength P = halfLength P := by omega
  have hp := getElem?_pairs_gv (normalizedDigits b P) (halfLength P) hi
  unfold nextCoeffField outputDigit gv
  rw [hp, hm]
  simp only [Option.getD_some, Int.natCast_add, gv]
  omega

theorem even_output_midpoint (b : Nat) (P : List Nat) (hsym : P.reverse = P)
    (he : P.length % 2 = 0) (hh : 0 < halfLength P) :
    outputDigit b P (halfLength P) = coeffField P (halfLength P-1) +
      lowCarryField b P (halfLength P) - (b : Int)*lowCarryField b P (halfLength P+1) := by
  have hn := half_even P he
  have hi : halfLength P < P.length := by omega
  have him : halfLength P-1 < P.length := by omega
  have hindex : P.length-1-(halfLength P-1)=halfLength P := by omega
  have hsymh := gv_reverse P (halfLength P-1) him
  rw [hsym, hindex] at hsymh
  unfold outputDigit
  rw [normalizedDigits_get b P _ hi, norm_digit_balance_int b P 0 _ hi]
  simp only [coeffField, lowCarryField, hsymh]

theorem even_midpoint_balance (b q p a c o : Int) (ho : o=p+a-b*c) :
    Cong (modulus b) (q*(-b*p-b*a+c)+(q*b)*(2*o)) (q*(b*o)) := by
  have ht : 2*o=o+o := by omega
  rw [ht, ho]
  unfold Cong modulus
  refine ⟨-(q*c), ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.one_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem physical_zero_flux (b : Nat) (P : List Nat) (hsym : P.reverse = P)
    (hg : overflow b P = 0) (L : Nat) (hL : 2 ≤ L) (hcut : L < halfLength P-1) :
    Cong (modulus b)
      (weightedWindow b (nextCoeffField b P) L (halfLength (pairs (normalizedDigits b P))))
      (2*weightedWindow b (coeffField P) L (halfLength P) +
        lowerBoundary b P L + midpointBoundary b P) := by
  have hpos : 0 < halfLength P := by omega
  have hwidth : halfLength P ≤ P.length := by unfold halfLength; omega
  have hbound : overflow b P ≤ 1 := by omega
  rw [next_half_length b P hbound, hg, Nat.add_zero]
  change Cong _ (weightedWindow _ _ L (halfLength P)) _
  have ht := actual_zero_window b P hsym hg L (halfLength P) (by omega) hpos hwidth
  by_cases he : P.length % 2 = 0
  · have hn := half_even P he
    have hi : P.length-halfLength P=halfLength P := by omega
    have hb : highCarryField b P (halfLength P) = lowCarryField b P (halfLength P) := by
      simp only [highCarryField, lowCarryField, hi]
    rw [hb] at ht
    have heq : -(b : Int)*lowCarryField b P (halfLength P)+lowCarryField b P (halfLength P) =
        (1-(b : Int))*lowCarryField b P (halfLength P) := by
      rw [Int.sub_mul, Int.one_mul]
      rw [Int.neg_mul]
      omega
    rw [heq] at ht
    simpa only [midpointBoundary, he, hg, if_true] using ht
  · have hn := half_odd P he
    have hi : P.length-halfLength P=halfLength P-1 := by omega
    have hb : highCarryField b P (halfLength P) = lowCarryField b P (halfLength P-1) := by
      simp only [highCarryField, lowCarryField, hi]
    rw [hb] at ht
    simpa only [midpointBoundary, he, hg, if_true, if_false,
      Int.neg_mul, Int.sub_eq_add_neg, Int.add_comm] using ht

theorem physical_one_flux (b : Nat) (P : List Nat) (hsym : P.reverse = P)
    (hg : overflow b P = 1) (L : Nat) (hL : 2 ≤ L) (hcut : L < halfLength P-1) :
    Cong (modulus b)
      (weightedWindow b (nextCoeffField b P) L (halfLength (pairs (normalizedDigits b P))))
      (((b : Int)+1)*weightedWindow b (coeffField P) L (halfLength P) +
        lowerBoundary b P L + midpointBoundary b P) := by
  have hpos : 0 < halfLength P := by omega
  have hwidth : halfLength P ≤ P.length := by unfold halfLength; omega
  have hbound : overflow b P ≤ 1 := by omega
  have ht := actual_one_window b P hsym hg L (halfLength P) (by omega) (by omega) hwidth
  rw [next_half_length b P hbound, hg]
  by_cases he : P.length % 2 = 0
  · have hn := half_even P he
    have hhalf : (P.length+1+1)/2=halfLength P+1 := by omega
    rw [hhalf, weightedWindow_succ]
    have hi : P.length-(halfLength P-1)=halfLength P+1 := by omega
    have hb : highCarryField b P (halfLength P-1) = lowCarryField b P (halfLength P+1) := by
      simp only [highCarryField, lowCarryField, hi]
    rw [hb] at ht
    have hmid := even_new_midpoint b P he hg hpos
    have hbal := even_output_midpoint b P hsym he hpos
    have hp : (b : Int)^halfLength P = (b : Int)^(halfLength P-1)*(b : Int) := by
      have heh : halfLength P=(halfLength P-1)+1 := by omega
      rw [heh, Int.pow_succ]
      congr 1 <;> omega
    have hm := even_midpoint_balance b ((b : Int)^(halfLength P-1))
      (coeffField P (halfLength P-1)) (lowCarryField b P (halfLength P))
      (lowCarryField b P (halfLength P+1)) (outputDigit b P (halfLength P)) hbal
    have hadd := ht.add (Cong.refl (modulus b)
      ((b : Int)^halfLength P * nextCoeffField b P (halfLength P)))
    have htail := (Cong.refl (modulus b)
      (((b : Int)+1)*weightedWindow b (coeffField P) L (halfLength P)+lowerBoundary b P L)).add hm
    rw [hmid, hp] at hadd
    rw [Int.add_assoc] at hadd
    have hh := hadd.trans htail
    simpa only [midpointBoundary, he, hg, if_true, Nat.one_ne_zero, if_false, hmid, hp] using hh
  · have hn := half_odd P he
    have hhalf : (P.length+1+1)/2=halfLength P := by omega
    rw [hhalf]
    have hi : P.length-(halfLength P-1)=halfLength P := by omega
    have hb : highCarryField b P (halfLength P-1) = lowCarryField b P (halfLength P) := by
      simp only [highCarryField, lowCarryField, hi]
    rw [hb] at ht
    have heq : -(b : Int)*coeffField P (halfLength P-1) -
        (b : Int)*lowCarryField b P (halfLength P)+lowCarryField b P (halfLength P) =
        -(b : Int)*coeffField P (halfLength P-1)+(1-(b : Int))*lowCarryField b P (halfLength P) := by
      rw [Int.sub_mul, Int.one_mul]
      omega
    rw [heq] at ht
    simpa only [midpointBoundary, he, hg, if_false, Nat.one_ne_zero] using ht

theorem ordinary_step_flux (b : Nat) (hb : 2 ≤ b) (D : List Nat) (hD : Canonical b D)
    (L : Nat) (hL : 2 ≤ L) (hcut : L < halfLength (pairs D)-1) :
    let P := pairs D
    let Q := pairs (digits b (step b (val b D)))
    Cong (modulus b) (weightedWindow b (coeffField Q) L (halfLength Q))
      ((if overflow b P=0 then 2 else (b : Int)+1)*weightedWindow b (coeffField P) L (halfLength P)+
        lowerBoundary b P L+midpointBoundary b P) := by
  dsimp only
  have hne : D ≠ [] := by intro he; simp [he, halfLength, pairs] at hcut
  rw [normalized_pair_digits b hb D hne hD]
  have hg : overflow b (pairs D) ≤ 1 := pair_carry_le_one b hb D hD
  have hs := pairs_reverse D
  have hcases : overflow b (pairs D)=0 ∨ overflow b (pairs D)=1 := by omega
  rcases hcases with hg|hg
  · simpa only [hg, if_true, nextCoeffField, coeffField] using
      physical_zero_flux b (pairs D) hs hg L hL hcut
  · simpa only [hg, Nat.one_ne_zero, if_false, nextCoeffField, coeffField] using
      physical_one_flux b (pairs D) hs hg L hL hcut

end PaperCentreBoundaryFlux
