import Lean

/- Arithmetic core draft for the reflected hit-mask equivalences.
   The original digit bridge and affine verifier remain separate obligations.
   Not kernel-replayed in this environment. -/
namespace ReflectedHitMask

theorem reflectedTransport (e f b₀ b₁ r₀ r₁ c d x y : Int)
    (he : e = b₀ + b₁ + c - x + y)
    (hf : f = r₀ + r₁ + d - y + x) :
    e + f = (b₀ + r₁) + (b₁ + r₀) + c + d := by
  omega

theorem flatCongruence (t c : Int)
    (ht : -2 ≤ t ∧ t ≤ 2) (hc : 0 ≤ c ∧ c ≤ 1)
    (h : (t+c)%9 = 0) : t = -c := by
  omega

theorem adjacentMaskUnique (T d : Nat → Int) (M : Nat)
    (h0 : T 0 = d 0)
    (hs : ∀ i, i < M → T (i+1)+T i=d (i+1)+d i) :
    ∀ i, i ≤ M → T i=d i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have h := hs i (by omega)
    have hh := ih (by omega)
    omega

theorem smallDigitNoCarry (a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) :
    (a+b)/10=0 := by
  omega

theorem flatPositiveWitness (T c : Nat → Int) (i : Nat)
    (h : 0 < T i) (hc : 0 ≤ c i) :
    ¬ (∀ j, T j = -c j) := by
  intro hEq
  have hh := hEq i
  omega

theorem growthNegativeWitness (T d : Nat → Int) (i : Nat)
    (h : T i < 0) (hd : 0 ≤ d i) :
    ¬ (∀ j, T j = d j) := by
  intro hEq
  have hh := hEq i
  omega

theorem mixedSignsExcludeMasks (T c d : Nat → Int) (i j : Nat)
    (hp : 0 < T i) (hn : T j < 0)
    (hc : 0 ≤ c i) (hd : 0 ≤ d j) :
    ¬ (∀ k, T k = -c k) ∧ ¬ (∀ k, T k = d k) :=
  ⟨flatPositiveWitness T c i hp hc, growthNegativeWitness T d j hn hd⟩

end ReflectedHitMask
