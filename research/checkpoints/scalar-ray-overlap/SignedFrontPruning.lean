import P196.Foundations.LychrelDigitSums

/-!
Candidate signed scalar-ray pruning arithmetic. This checkpoint is NOT
registered or claimed kernel-verified. See signed-front-pruning.md for
the paper proof, physical scope, and exact outstanding existence premise.
-/

namespace Fusion196.SignedFrontPruning

def Phase (r e : Int) : Prop :=
  (e = 0 ∧ 0 ≤ r ∧ r ≤ 4) ∨ (e = 1 ∧ 5 ≤ r ∧ r ≤ 9)

def Bit (c : Int) : Prop := 0 ≤ c ∧ c ≤ 1

def Digit (d : Int) : Prop := 0 ≤ d ∧ d ≤ 9

def Neutral (r e d : Int) : Prop := d = 0 ∨ d = 9 * (1 - 2 * e)

-- A zero G output at the next inner position, together with the
-- already-cancelled downstream column, forces matching carry signs.
theorem cancelColumn (r e x A B c : Int)
    (hp : Phase r e)
    (ha : Bit (A + e)) (hb : Bit (B + e)) (hc : Bit c)
    (hd : Digit (2*r + x + c - 10*(A+e)))
    (hz : x + A - 10*B = 0) :
    A = B ∧ x = 9*B := by
  unfold Phase at hp
  unfold Bit at ha hb hc
  unfold Digit at hd
  rcases hp with ⟨he, h0, h4⟩ | ⟨he, h5, h9⟩
  · omega
  · omega

-- For 1..8, both members of the neutral alphabet force the outgoing
-- carry irrespective of the incoming carry. This is false at q=9,
-- which is why the two extreme scalar phases are treated separately.
theorem neutralForcesCarry (r e d c out : Int)
    (hp : Phase r e) (hr : 1 ≤ r ∧ r ≤ 8)
    (hn : Neutral r e d) (hc : Bit c) (ho : Bit out)
    (hd : Digit (2*r+d+c-10*out)) :
    d = 9*(out-e) := by
  unfold Phase at hp
  unfold Neutral at hn
  unfold Bit at hc ho
  unfold Digit at hd
  rcases hp with ⟨he, h0, h4⟩ | ⟨he, h5, h9⟩
  · rcases hn with hz | hn <;> omega
  · rcases hn with hz | hn <;> omega

theorem flatFarCarry (r e d c B : Int)
    (hp : Phase r e) (hc : Bit c) (hb : Bit (B+e))
    (hl : Digit (2*r+d+c-10*e))
    (hh : Digit (2*r+d+e-10*(B+e))) :
    B=0 := by
  unfold Phase at hp
  unfold Bit at hc hb
  unfold Digit at hl hh
  rcases hp with ⟨he, h0, h4⟩ | ⟨he, h5, h9⟩
  · omega
  · omega

theorem flatFrontNonzero (d x : Int)
    (hd : d ≠ 0) (hx : -1 ≤ x ∧ x ≤ 1) :
    2*d+x ≠ 0 := by omega

-- Index i is the inner member of the adjacent pair i,i+1 in the old
-- scalar ray; this expression is the new paired deviation at i+1.
def growPairDeviation (D L H : Nat → Int) (i : Nat) : Int :=
  D (i+1) + D i + L (i+1) - 10*L (i+2) + H (i+1) - 10*H i

def LowDigits (r e : Int) (D L : Nat → Int) : Prop :=
  ∀ i, Digit (2*r + D i + (L i+e) - 10*(L (i+1)+e))

def HighDigits (r e : Int) (D H : Nat → Int) : Prop :=
  ∀ i, Digit (2*r + D i + (H (i+1)+e) - 10*(H i+e))

-- Exact backward propagation from an actually scalar far boundary.
-- K is any sufficiently far cut, not a finite search bound.
theorem neutralTailNecessary (r e : Int) (D L H : Nat → Int)
    (M K : Nat) (hp : Phase r e)
    (lb : ∀ i, Bit (L i+e)) (hb : ∀ i, Bit (H i+e))
    (low : LowDigits r e D L)
    (far : ∀ i, K ≤ i → D i = 0 ∧ L (i+1) = 0 ∧ H i = 0)
    (out : ∀ i, M ≤ i → growPairDeviation D L H i = 0) :
    ∀ i, M ≤ i → D i = 9*H i ∧ L (i+1) = H i := by
  have back : ∀ n : Nat, ∀ i : Nat, M ≤ i → K ≤ i+n →
      D i = 9*H i ∧ L (i+1) = H i := by
    intro n
    induction n with
    | zero =>
      intro i hi hk
      have hf := far i (by omega)
      omega
    | succ n ih =>
      intro i hi hk
      have hs := ih (i+1) (by omega) (by omega)
      have ho := out i hi
      unfold growPairDeviation at ho
      have hz : D i + L (i+1) - 10*H i = 0 := by omega
      have hc := cancelColumn r e (D i) (L (i+1)) (H i) (L i+e)
        hp (lb (i+1)) (hb i) (lb i) (low i) hz
      exact ⟨hc.2, hc.1⟩
  intro i hi
  exact back K i hi (by omega)

theorem neutralTailSufficient (r e : Int) (D L H : Nat → Int)
    (M : Nat) (hp : Phase r e) (hr : 1 ≤ r ∧ r ≤ 8)
    (lb : ∀ i, Bit (L i+e)) (hb : ∀ i, Bit (H i+e))
    (low : LowDigits r e D L) (high : HighDigits r e D H)
    (hn : ∀ i, M ≤ i → Neutral r e (D i)) :
    ∀ i, M ≤ i → growPairDeviation D L H i = 0 := by
  intro i hi
  have hi' : M ≤ i+1 := by omega
  have a := neutralForcesCarry r e (D i) (L i+e) (L (i+1)+e)
    hp hr (hn i hi) (lb i) (lb (i+1)) (low i)
  have b := neutralForcesCarry r e (D i) (H (i+1)+e) (H i+e)
    hp hr (hn i hi) (hb (i+1)) (hb i) (high i)
  have c := neutralForcesCarry r e (D (i+1)) (L (i+1)+e) (L (i+2)+e)
    hp hr (hn (i+1) hi') (lb (i+1)) (lb (i+2)) (low (i+1))
  have d := neutralForcesCarry r e (D (i+1)) (H (i+2)+e) (H (i+1)+e)
    hp hr (hn (i+1) hi') (hb (i+2)) (hb (i+1)) (high (i+1))
  unfold growPairDeviation
  omega

theorem neutralTailIff (r e : Int) (D L H : Nat → Int)
    (M K : Nat) (hp : Phase r e) (hr : 1 ≤ r ∧ r ≤ 8)
    (lb : ∀ i, Bit (L i+e)) (hb : ∀ i, Bit (H i+e))
    (low : LowDigits r e D L) (high : HighDigits r e D H)
    (far : ∀ i, K ≤ i → D i = 0 ∧ L (i+1) = 0 ∧ H i = 0) :
    (∀ i, M ≤ i → growPairDeviation D L H i = 0) ↔
      (∀ i, M ≤ i → Neutral r e (D i)) := by
  constructor
  · intro hout i hi
    have h := neutralTailNecessary r e D L H M K hp lb hb low far hout i hi
    have hb' := hb i
    unfold Bit at hb'
    unfold Phase at hp
    unfold Neutral
    rcases hp with ⟨he, h0, h4⟩ | ⟨he, h5, h9⟩
    · omega
    · omega
  · exact neutralTailSufficient r e D L H M hp hr lb hb low high

theorem flatSymmetricColumn (a b c d : Int)
    (hab : -1 ≤ a-b ∧ a-b ≤ 1)
    (hcd : -1 ≤ c-d ∧ c-d ≤ 1)
    (h : a-b=10*(c-d)) :
    a=b ∧ c=d := by omega

end Fusion196.SignedFrontPruning

#print axioms Fusion196.SignedFrontPruning.cancelColumn
#print axioms Fusion196.SignedFrontPruning.neutralForcesCarry
#print axioms Fusion196.SignedFrontPruning.flatFarCarry
#print axioms Fusion196.SignedFrontPruning.flatFrontNonzero
#print axioms Fusion196.SignedFrontPruning.neutralTailNecessary
#print axioms Fusion196.SignedFrontPruning.neutralTailSufficient
#print axioms Fusion196.SignedFrontPruning.neutralTailIff
#print axioms Fusion196.SignedFrontPruning.flatSymmetricColumn
