import Lean

namespace Rec0AffineUniformDraft

-- Standalone local carry calculation; this is not the original orbit bridge.
def norm : List Nat → Nat → List Nat × Nat
  | [], h => ([], h)
  | c :: cs, h =>
    let r := norm cs ((c+h)/10)
    ((c+h)%10 :: r.1, r.2)

theorem stationary (c h : Nat) (hc : c ≤ 18) (hh : h ≤ 1) :
    (c+(c+h)/10)/10 = (c+h)/10 := by
  omega

theorem norm_replicate_stationary (c h n : Nat) (hs : (c+h)/10 = h) :
    norm (List.replicate n c) h = (List.replicate n ((c+h)%10), h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, norm, hs, ih]

theorem uniform_norm (c h n : Nat) (hc : c ≤ 18) (hh : h ≤ 1) :
    norm (List.replicate (n+1) c) h =
      ((c+h)%10 :: List.replicate n ((c+(c+h)/10)%10), (c+h)/10) := by
  have hs := stationary c h hc hh
  simp [List.replicate_succ, norm,
    norm_replicate_stationary c ((c+h)/10) n hs]

-- Abstract affine macro return; the parameters are actual natural numbers.
def run (F : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => F (run F k n)

theorem run_add (F : Nat → Nat) (a b n : Nat) :
    run F (a+b) n = run F b (run F a n) := by
  induction b with
  | zero => simp [run]
  | succ b ih =>
    simp [Nat.add_succ, run, ih]

theorem macro_boundary (F : Nat → Nat) (pack : Nat → Nat → Nat)
    (T dq dm q0 m0 : Nat)
    (h : ∀ q m, q0 ≤ q → m0 ≤ m →
      run F T (pack q m) = pack (q+dq) (m+dm)) :
    ∀ k, run F (k*T) (pack q0 m0) = pack (q0+k*dq) (m0+k*dm) := by
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_mul, run_add, ih]
    have hq : q0 ≤ q0+k*dq := by omega
    have hm : m0 ≤ m0+k*dm := by omega
    rw [h _ _ hq hm]
    simp [Nat.succ_mul, Nat.add_assoc]

theorem macro_safe (F : Nat → Nat) (ok : Nat → Prop)
    (pack : Nat → Nat → Nat) (T dq dm q0 m0 : Nat)
    (hT : 0 < T)
    (h : ∀ q m, q0 ≤ q → m0 ≤ m →
      run F T (pack q m) = pack (q+dq) (m+dm))
    (hs : ∀ q m j, q0 ≤ q → m0 ≤ m → j < T →
      ok (run F j (pack q m))) :
    ∀ i, ok (run F i (pack q0 m0)) := by
  intro i
  have he : i/T*T + i%T = i := by
    have hh := Nat.mod_add_div i T
    omega
  rw [← he, run_add, macro_boundary F pack T dq dm q0 m0 h]
  apply hs
  · omega
  · omega
  · exact Nat.mod_lt i hT

end Rec0AffineUniformDraft
