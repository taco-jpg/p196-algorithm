import Std

/-! Exact local arithmetic for the compensated five-loop M6 -> M7
    tile transform. The original decimal word/center adapter is separate. -/
namespace Fusion196.CompensatedM7
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

inductive Tile where
  | a | b | d | h | cl | ch
  deriving DecidableEq, Repr

def len : Tile → Nat
  | .a => 2 | .b => 3 | .d => 4 | .h => 6
  | .cl => 7 | .ch => 7

def mirror : Tile → Tile
  | .cl => .ch | .ch => .cl | t => t

def x : Tile → Nat
  | .a => 77 | .b => 838 | .d => 8448 | .h => 845548
  | .cl => 5900248 | .ch => 8420095

def dr : Tile → Nat
  | .a => 11 | .b => 111 | .d => 1101 | .h => 111111
  | .cl => 1110001 | .ch => 1100001

def y (t : Tile) : Nat := 22*x t-99*dr t

def k6 : Tile → Nat
  | .a => 6 | .b => 7 | .d => 7 | .h => 7
  | .cl => 1 | .ch => 7

def r6 : Tile → Nat
  | .a => 5 | .b => 447 | .d => 6857 | .h => 602067
  | .cl => 9915357 | .ch => 6341991

def revBlock : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => (z%10)*10^n + revBlock n (z/10)

def b6 (t : Tile) (k : Nat) : Nat :=
  if r6 t % 10 + k ≥ 10 then 1 else 0

theorem m6_tile (t : Tile) :
    99*dr t ≤ 22*x t ∧
    y t = k6 t * 10^(len t) + r6 t ∧
    r6 t + 7 < 10^(len t) := by
  cases t <;> decide

/-- Exact local one-carry reversal adjustment; revBlock is padded. -/
theorem reversal_delta (t : Tile) (k : Nat)
    (hk : k=0 ∨ k=1 ∨ k=6 ∨ k=7) :
    revBlock (len t) (r6 t+k) + 99*b6 t k*10^(len t-2) =
      revBlock (len t) (r6 t) + k*10^(len t-1) := by
  rcases hk with h|h|h|h <;> subst k <;> cases t <;> decide

theorem b6_exact (t : Tile) (k : Nat)
    (hk : k=0 ∨ k=1 ∨ k=6 ∨ k=7) :
    b6 t k = (if t=.ch ∨ k≤1 then 0 else 1) := by
  rcases hk with h|h|h|h <;> subst k <;> cases t <;> decide

-- The uncorrected seventh-clock tile amplitude y + 10*rev(y_mirror).
def zq : Tile → Int
  | .a => 56 | .b => 81 | .d => 83 | .h => 83
  | .cl => 21 | .ch => 82

def zr : Tile → Int
  | .a => 65 | .b => 917 | .d => 5527 | .h => 622737
  | .cl => 9059027 | .ch => 9861901

def scale : Tile → Int
  | .a => 100 | .b => 1000 | .d => 10000 | .h => 1000000
  | .cl => 10000000 | .ch => 10000000

theorem m7_tile (t : Tile) :
    (y t : Int) + 10*(revBlock (len t+1) (y (mirror t)) : Int) =
      zq t*scale t+zr t := by
  cases t <;> decide

theorem scale_pow (t : Tile) : scale t = 10^(len t) := by
  cases t <;> decide

/-- Reflected-side seventh-clock correction, from the complete adjacent tile. -/
def correction (t : Tile) (next : Option Tile) : Bool :=
  if t=.cl ∨ next=none ∨ next=some .ch then false else true

theorem cl_correction (n : Option Tile) : correction .cl n = false := by
  simp [correction]

def carry (t : Tile) (b : Bool) (k : Int) : Int :=
  zq t-(if b then 99 else 0)+(zr t+k)/scale t

def block (t : Tile) (k : Int) : Int :=
  (zr t+k)%scale t

/-- All internal carries stay bounded in the exact physical grammar.
    The only negative outgoing carry below -18 is a regular A tile. -/
theorem carry_range (t : Tile) (b : Bool) (k : Int)
    (hk : -43≤k ∧ k≤83) (hc : t=.cl → b=false) :
    -43≤carry t b k ∧ carry t b k≤83 ∧
    (carry t b k < -18 → t=.a ∧
      (carry t b k = -43 ∨ carry t b k = -42)) := by
  cases t <;> cases b <;>
    simp [carry,zq,zr,scale] at hc ⊢ <;> omega

/-- Local normalization of the corrected signed amplitude. -/
theorem normalize (t : Tile) (b : Bool) (k : Int)
    (_hk : -43≤k ∧ k≤83) :
    0≤block t k ∧ block t k<scale t ∧
    (zq t-(if b then 99 else 0))*scale t+zr t+k =
      carry t b k*scale t+block t k := by
  cases t <;> cases b <;>
    simp [block,carry,zq,zr,scale] <;> omega

/-- Explicit true top blocks, including the +99*E/10 correction. -/
theorem top_m6 (k : Int) (hk : 1≤k ∧ k≤7) :
    76341991+k+99000000 = 17*10000000+(5341991+k) ∧
    0≤5341991+k ∧ 5341991+k<10000000 := by omega

theorem top_m7 (k : Int) (hk : -43≤k ∧ k≤83) :
    829861901+k+99000000 = 92*10000000+(8861901+k) ∧
    0≤8861901+k ∧ 8861901+k<10000000 := by omega

theorem first_m7 : (219059027 : Int)-99 =
    21*10000000+9058928 := by decide

def digit (n p : Int) : Int := (n/p)%10

def oldAlphabet (q : Int) : Prop :=
  q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=9 ∨ q=16

theorem d_thousands (k : Int) (hk : -43≤k ∧ k≤83) :
    digit (block .d k) 1000 = 5 := by
  simp [digit,block,zr,scale]
  omega

theorem d_hundreds (k : Int) (hk : -18≤k ∧ k≤83) :
    digit (block .d k) 100 = 5 ∨ digit (block .d k) 100 = 6 := by
  simp [digit,block,zr,scale]
  omega

theorem d_internal_or_two_low (u v : Int)
    (hu : -43≤u ∧ u≤83) (hv : -43≤v ∧ v≤83) :
    ¬oldAlphabet (digit (block .d u) 100 + digit (block .d v) 1000) ∨
    ¬oldAlphabet (digit (block .d u) 1000 + digit (block .d v) 100) ∨
    (u < -18 ∧ v < -18) := by
  by_cases h : -18≤u
  · left
    have h1 := d_hundreds u ⟨h,hu.2⟩
    have h2 := d_thousands v hv
    unfold oldAlphabet
    omega
  · by_cases h' : -18≤v
    · right; left
      have h1 := d_hundreds v ⟨h',hv.2⟩
      have h2 := d_thousands u hu
      unfold oldAlphabet
      omega
    · right; right; omega

/-- If both neighboring A tiles force low carries, the next reflected A
    receives D outgoing -16, has units9, and the D tens8 gives raw17. -/
theorem d_two_low_forbidden (u v : Int)
    (hu : u = -43 ∨ u = -42) (hv : v = -43 ∨ v = -42) :
    ¬oldAlphabet (digit (block .d u) 10 +
      digit (block .a (carry .d (correction .d (some .a)) v)) 1) := by
  rcases hu with h|h <;> rcases hv with h'|h' <;>
    subst u <;> subst v <;>
    unfold oldAlphabet digit block carry correction zr scale zq <;> decide

/-- A D tile, preceded on both physical orientations by complete tiles.
    Its two internal reflected pairs are incompatible with the old alphabet,
    or both previous tiles are A and the next reflected A supplies another
    incompatible pair. Reflection geometry is recorded separately below. -/
theorem every_d_local (p q : Tile) (u v : Int)
    (hu : -43≤u ∧ u≤83) (hv : -43≤v ∧ v≤83) :
    let a := carry p (correction p (some .d)) u
    let b := carry q (correction q (some .d)) v
    ¬oldAlphabet (digit (block .d a) 100 + digit (block .d b) 1000) ∨
    ¬oldAlphabet (digit (block .d a) 1000 + digit (block .d b) 100) ∨
    (p=.a ∧ q=.a ∧
      ¬oldAlphabet (digit (block .d a) 10 +
        digit (block .a (carry .d (correction .d (some .a)) b)) 1)) := by
  dsimp only
  have hp : p=.cl → correction p (some .d)=false := by
    intro h; rw [h]; exact cl_correction _
  have hq : q=.cl → correction q (some .d)=false := by
    intro h; rw [h]; exact cl_correction _
  have ha := carry_range p (correction p (some .d)) u hu hp
  have hb := carry_range q (correction q (some .d)) v hv hq
  rcases d_internal_or_two_low _ _ ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨hp',ha'⟩ := ha.2.2 h.1
    obtain ⟨hq',hb'⟩ := hb.2.2 h.2
    exact Or.inr (Or.inr ⟨hp',hq',d_two_low_forbidden _ _ ha' hb'⟩)

/-- True width W+2 means D local indices 2,3 reflect to partner 3,2,
    and local index1 to the first cell just after the partner tile. -/
theorem d_reflection (W p : Nat) (h : p+4≤W) :
    W+1-(p+2)=(W-p-4)+3 ∧
    W+1-(p+3)=(W-p-4)+2 ∧
    W+1-(p+1)=(W-p-4)+4 := by omega

#print axioms m6_tile
#print axioms reversal_delta
#print axioms b6_exact
#print axioms m7_tile
#print axioms carry_range
#print axioms normalize
#print axioms top_m6
#print axioms top_m7
#print axioms first_m7
#print axioms every_d_local
#print axioms d_reflection
end Fusion196.CompensatedM7
