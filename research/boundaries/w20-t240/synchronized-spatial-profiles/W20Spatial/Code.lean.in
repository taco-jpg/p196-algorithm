import W20Spatial.Trace

/-!
An injective code on legal cut profiles. An even time stores two bits and
a decimal digit. At the following odd time there is no delayed digit.
-/
namespace W20Spatial
open W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def Good (p : Profile) : Prop := ∀ i, Valid i.val (p i)

theorem good_of_trace (cs : List Column) (p : Profile) (h : Trace cs p) : Good p :=
  fun i => ((trace_iff cs p).mp h i).1

def even (j : Fin 120) : Time := ⟨2*j.val,by omega⟩
def odd  (j : Fin 120) : Time := ⟨2*j.val+1,by omega⟩

def pairCode (a b : Port) : Nat :=
  a.lo + 2*a.hi + 4*b.lo + 8*b.hi + 16*a.delay

def unit (p : Profile) (i : Nat) : Nat :=
  if hi : i < 120 then pairCode (p (even ⟨i,hi⟩)) (p (odd ⟨i,hi⟩)) else 0

private theorem unit_lt (p : Profile) (hp : Good p) (i : Nat) : unit p i < 160 := by
  unfold unit
  split
  · rename_i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := hp (even ⟨i,hi⟩)
    obtain ⟨h₄,h₅,_⟩ := hp (odd ⟨i,hi⟩)
    unfold pairCode
    omega
  · decide

private theorem pair_eq (a b c d : Port) (t u : Nat) (hu : clock u = 0)
    (ha : Valid t a) (hb : Valid u b) (hc : Valid t c) (hd : Valid u d)
    (he : pairCode a b = pairCode c d) : a = c ∧ b = d := by
  cases a; cases b; cases c; cases d
  simp only [Valid,Legal,pairCode,hu,true_implies,Port.mk.injEq] at *
  omega

private def pack (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => d n + 160 * pack d n

private theorem pack_lt (d : Nat → Nat) (hd : ∀ i, d i < 160) (n : Nat) :
    pack d n < 160^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ]
    have := hd n
    omega

private theorem pack_eq (a b : Nat → Nat) (ha : ∀ i, a i < 160) (hb : ∀ i, b i < 160)
    (n : Nat) (he : pack a n = pack b n) :
    ∀ i, i < n → a i = b i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pack, pack] at he
    have h₁ := ha n
    have h₂ := hb n
    intro i hi
    by_cases h : i = n
    · subst i; omega
    exact ih (by omega) i (by omega)

def capacity : Nat := 160^120
def code (p : Profile) : Nat := pack (unit p) 120

theorem code_lt (p : Profile) (hp : Good p) : code p < capacity :=
  pack_lt _ (unit_lt p hp) _

theorem code_inj (p q : Profile) (hp : Good p) (hq : Good q)
    (he : code p = code q) : p = q := by
  have eq : ∀ j, p (even j) = q (even j) ∧ p (odd j) = q (odd j) := by
    intro j
    have h := pack_eq _ _ (unit_lt p hp) (unit_lt q hq) 120 he j.val j.isLt
    simp only [unit, j.isLt, ↓reduceDIte] at h
    have hg : clock (odd j).val = 0 := by
      simp only [clock,odd]
      split <;> omega
    exact pair_eq _ _ _ _ _ _ hg (hp (even j)) (hp (odd j)) (hq (even j)) (hq (odd j)) h
  funext i
  let j : Fin 120 := ⟨i.val/2,by omega⟩
  by_cases hi : i.val % 2 = 0
  · have h : i = even j := by apply Fin.ext; dsimp [even,j]; omega
    rw [h]
    exact (eq j).1
  · have h : i = odd j := by apply Fin.ext; dsimp [odd,j]; omega
    rw [h]
    exact (eq j).2

end W20Spatial
