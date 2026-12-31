import Std

/-! Private N76 moving-cut arithmetic. The constants are projected from the
pinned 76-frame table (frames.json SHA256 2820654c3c4d5b82342bc2a5f42e67f0958ff1da219560d8006b4a1d39acf385).
The local projection to the published original checker is a separate obligation.
No search, witness or global exclusion is asserted. -/
namespace N76MovingCutPorts

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def carry (a c : Nat) := (a+c)/10
def digit (a c : Nat) := (a+c)%10

structure LeftCut where
  phase : Nat
  inlet : Nat
  shifted : Bool
  fixed0 : Nat
  fixed1 : Nat
  accept0 : Bool
  accept1 : Bool
  target : Nat
  allowed : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- `shifted` means a fixed digit, not the high-normalized source coefficient,
occupies the first column of the actual middle window. -/
def leftCuts : Fin 10 → LeftCut := fun i =>
  #[⟨7,0,false,0,0,true,false,17,[(8,1,0)]⟩,
    ⟨15,0,false,0,0,false,true,3,[(11,1,1)]⟩,
    ⟨22,0,true,4,5,true,true,10,[(6,0,0),(6,1,0),(15,0,1),(15,1,1)]⟩,
    ⟨30,1,true,5,6,true,true,6,[(0,0,0),(0,1,0),(9,1,1)]⟩,
    ⟨37,1,false,0,0,true,false,17,[(8,0,0)]⟩,
    ⟨45,0,false,0,0,true,false,16,[(8,0,0)]⟩,
    ⟨53,0,false,0,0,true,false,18,[(9,0,0)]⟩,
    ⟨60,1,true,5,6,true,true,5,[(9,0,0)]⟩,
    ⟨68,1,true,9,0,true,false,17,[(7,0,0),(7,1,0)]⟩,
    ⟨75,1,false,0,0,true,false,13,[(6,0,0)]⟩][i]

def LeftCut.firstOK (f : LeftCut) (a h : Nat) : Bool :=
  let e := carry a h
  (if e == 0 then f.accept0 else f.accept1) &&
  (digit a f.inlet + (if f.shifted then
    if e == 0 then f.fixed0 else f.fixed1 else digit a h) == f.target)

/-- Exact local options at all ten moving cuts. The high inlet `h` is the
normalization carry of the reversed remainder; it is not a free physical port.
This table neither constructs nor assumes a compatible sequence of remainders. -/
theorem left_cut_exact : ∀ i : Fin 10, ∀ a : Fin 19, ∀ h : Fin 2,
    (leftCuts i).firstOK a.val h.val = true ↔
      (a.val,h.val,carry a.val h.val) ∈ (leftCuts i).allowed := by decide

structure OddCut where
  phase : Nat
  added0 : Nat
  added1 : Nat
  nextHighIn : Nat
  nextLowHead0 : Nat
  nextLowHead1 : Nat
  nextTarget : Nat
  forcedTail : Nat
  forcedNextExit : Nat
  deriving DecidableEq, Repr

def oddCuts : Fin 6 → OddCut := fun i =>
  #[⟨7,10,11,0,4,5,5,10,1⟩,
    ⟨15,10,11,1,0,1,2,10,1⟩,
    ⟨37,4,5,1,0,1,5,4,0⟩,
    ⟨45,10,11,0,4,5,5,10,1⟩,
    ⟨53,10,11,1,0,1,2,10,1⟩,
    ⟨75,4,5,1,0,1,5,4,0⟩][i]

def OddCut.newTail (f : OddCut) (e : Nat) := if e = 0 then f.added0 else f.added1

def OddCut.nextRightOK (f : OddCut) (e c : Nat) : Prop :=
  let y := f.newTail e
  let k := carry y c
  digit y f.nextHighIn + (if k = 0 then f.nextLowHead0 else f.nextLowHead1) = f.nextTarget

instance (f : OddCut) (e c : Nat) : Decidable (f.nextRightOK e c) := by
  unfold OddCut.nextRightOK
  infer_instance

/-- All six odd moving cuts must emit from low exit zero. Their following
right-border guard fixes the next terminal coefficient and next low exit,
for either possible actual preceding low carry. Phase75 wraps to phase0. -/
theorem odd_cut_two_phase_exact : ∀ i : Fin 6, ∀ e c : Fin 2,
    (oddCuts i).nextRightOK e.val c.val ↔
      e.val = 0 ∧ (oddCuts i).newTail e.val = (oddCuts i).forcedTail ∧
      carry ((oddCuts i).newTail e.val) c.val = (oddCuts i).forcedNextExit := by decide

/-- At every even moving cut the appended coefficient is the actual low exit
plus the reverse-normalized last digit (the high inlet is one). The next odd
right-border guard forces low exit zero. This excludes last coefficient18,
without selecting the incoming low carry. -/
theorem even_cut_last_ne_eighteen (b c d : Nat) :
    (hb : b ≤ 18) →
    (hc : c ≤ 1) →
    (hd : d ≤ 1) →
    (h : carry (carry b c + digit b 1) d = 0) →
    (b ≠ 18 ∧ carry b c + digit b 1 ≤ 9) := fun _hb hc hd h => by
  unfold carry digit at *
  omega

#print axioms left_cut_exact
#print axioms odd_cut_two_phase_exact
#print axioms even_cut_last_ne_eighteen
end N76MovingCutPorts
