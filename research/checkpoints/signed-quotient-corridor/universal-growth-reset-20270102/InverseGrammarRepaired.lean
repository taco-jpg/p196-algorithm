import Std

/-! Exact local arithmetic for the reduced-digit tape immediately after
a genuine decimal growth. The whole physical embedding is documented in
INVERSE_GRAMMAR.md; this file does not import the original transducer. -/
namespace UniversalGrowthResetInverse
set_option autoImplicit false
set_option maxHeartbeats 5000000

def bit (v : Int) : Prop := 0 ≤ v ∧ v ≤ 1
def digit (v : Int) : Prop := 0 ≤ v ∧ v ≤ 9

/-- Literal carry relation, written without Euclidean division. -/
def carry (q inBit outBit : Int) : Prop :=
  0 ≤ q + inBit - 10*outBit ∧ q + inBit - 10*outBit ≤ 9

/-- Low-first pair x,y; exterior cut l,h, interior cut L,H.
The common old raw digit sum is q=x+9*h. -/
def physicalPair (x y l h L H : Int) : Prop :=
  let q := x+9*h
  0 ≤ q ∧ q ≤ 18 ∧ y=q-9*L ∧ carry q l L ∧ carry q H h

/-- Four-state reduced snapshot inverse grammar. -/
def grammarPair (x y l h L H : Int) : Prop :=
  (x=y ∧ 1≤x ∧ x≤8 ∧ L=h) ∨
  (x=0 ∧ y=9 ∧ l=0 ∧ h=1 ∧ L=0 ∧ H=1) ∨
  (x=9 ∧ y=0 ∧ l=1 ∧ h=0 ∧ L=1 ∧ H=0) ∨
  (x=0 ∧ y=0 ∧ ((h=0 ∧ L=0) ∨ (l=1 ∧ h=1 ∧ L=1 ∧ H=1))) ∨
  (x=9 ∧ y=9 ∧ ((l=0 ∧ h=0 ∧ L=0 ∧ H=0) ∨ (h=1 ∧ L=1)))

theorem pair_iff (x y l h L H : Int)
    (hx : digit x) (hy : digit y)
    (hl : bit l) (hh : bit h) (hL : bit L) (hH : bit H) :
    physicalPair x y l h L H ↔ grammarPair x y l h L H := by
  unfold digit at hx hy
  unfold bit at hl hh hL hH
  unfold physicalPair grammarPair carry
  omega

/-- At a true odd center, q is twice an old decimal digit.
The high outgoing bit fixes the parity of the reduced center. -/
def oddPhysical (x l h : Int) : Prop :=
  let q := x+9*h
  0 ≤ q ∧ q ≤ 18 ∧ q%2=0 ∧ carry q l h

theorem odd_center_iff (x l h : Int) (hx : digit x)
    (hl : bit l) (_hh : bit h) :
    oddPhysical x l h ↔ x%2=h := by
  unfold digit at hx
  unfold bit at hl _hh
  unfold oddPhysical carry
  omega

/-- A genuine growth starts at physical cut (0,1). Its reduced tape
cannot have a leading zero. -/
theorem leading_positive (x y L H : Int)
    (hx : digit x) (hy : digit y) (hL : bit L) (_hH : bit H)
    (hp : physicalPair x y 0 1 L H) : 1≤y := by
  unfold digit at hx hy
  unfold bit at hL _hH
  unfold physicalPair carry at hp
  omega

theorem leading_odd_single (x : Int) (hx : digit x)
    (hp : oddPhysical x 0 1) : 1≤x := by
  unfold digit at hx
  unfold oddPhysical carry at hp
  omega

/-- If an asymmetric reduced 9 occurs at index i, the current
cut has low incoming1 and reflected outgoing0. These two exact
previous-column carries force the preceding reduced digit positive. -/
theorem slip_previous_positive (p incoming outgoing : Int)
    (hi : bit incoming) (_ho : bit outgoing)
    (hlo : carry p incoming 1) (hhi : carry p 0 outgoing) :
    1 ≤ p-9*outgoing := by
  unfold bit at hi _ho
  unfold carry at hlo hhi
  omega

/-- Every asymmetric reduced 9 therefore forces its own multiply11
outgoing carry, not merely some carry elsewhere on its run. -/
theorem adjacent_nine_forces (p incoming outgoing : Int)
    (hp : 1≤p) (hi : bit incoming) (ho : bit outgoing)
    (hf : carry (p+9) incoming outgoing) : outgoing=1 := by
  unfold bit at hi ho
  unfold carry at hf
  omega

/-- Finite least-significant-first integer encoding. -/
def encode : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, a => a 0 + 10*encode n (fun i => a (i+1))

/-- Signed decimal coefficients in [-1,2] cannot hide a nonzero word
in an integer zero. This avoids any unproved carry-free digit comparison. -/
theorem signed_zero_unique (n : Nat) :
    ∀ (a : Nat → Int),
      (∀ i, i<n → -1≤a i ∧ a i≤2) →
      encode n a=0 →
      ∀ i, i<n → a i=0 := by
  induction n with
  | zero =>
    intro _a _ha _hz i hi
    omega
  | succ n ih =>
    intro a ha hz i hi
    have hb := ha 0 (by omega)
    change a 0 + 10*encode n (fun j => a (j+1))=0 at hz
    have hzero : a 0=0 := by omega
    have htail : encode n (fun j => a (j+1))=0 := by omega
    cases i with
    | zero => exact hzero
    | succ i =>
      exact ih (fun j => a (j+1)) (fun j hj => ha (j+1) (by omega))
        htail i (by omega)

/-- Direct arithmetic hit audit: reflected reduced differences divided
by 9 are antisymmetric signed unit coefficients. A palindrome product
gives an encoding cancellation against a nonnegative reflected carry tape.
Both signed differences and all carries must then vanish. -/
theorem antisymmetric_carry_zero (n : Nat) (t c : Nat → Int)
    (ht : ∀ i, i<n → -1≤t i ∧ t i≤1)
    (hc : ∀ i, i<n → bit (c i))
    (hsym : ∀ i, i<n → t (n-1-i) = -t i)
    (hzero : encode n (fun i => t i+c i)=0) :
    ∀ i, i<n → t i=0 ∧ c i=0 := by
  have hb : ∀ i, i<n → -1≤t i+c i ∧ t i+c i≤2 := by
    intro i hi
    have hti := ht i hi
    have hci := hc i hi
    unfold bit at hci
    omega
  have hz := signed_zero_unique n (fun i => t i+c i) hb hzero
  intro i hi
  have hj : n-1-i<n := by omega
  have h1 := hz i hi
  have h2 := hz (n-1-i) hj
  change t i + c i = 0 at h1
  change t (n-1-i) + c (n-1-i) = 0 at h2
  have h3 := hsym i hi
  have h4 := hc i hi
  have h5 := hc (n-1-i) hj
  unfold bit at h4 h5
  omega

#print axioms pair_iff
#print axioms odd_center_iff
#print axioms leading_positive
#print axioms leading_odd_single
#print axioms slip_previous_positive
#print axioms adjacent_nine_forces
#print axioms signed_zero_unique
#print axioms antisymmetric_carry_zero
end UniversalGrowthResetInverse
