import Std
namespace N152LapCharge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Arithmetic bridge for the existing two-pass seam normalization.
-- This file does not assert equality to the public mwedgeOK checker.
def norm : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | a :: A, c =>
    let r := norm A ((a+c)/10)
    ((a+c)%10 :: r.1, r.2)

theorem sum_append (A B : List Nat) : (A++B).sum = A.sum+B.sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [ih, Nat.add_assoc]

theorem sum_reverse (A : List Nat) : A.reverse.sum = A.sum := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.reverse_cons, sum_append, ih]; simp [Nat.add_comm]

theorem sum_zip (A B : List Nat) (h : A.length = B.length) :
    (List.zipWith (·+·) A B).sum = A.sum+B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons,List.sum_cons,ih B h]
      omega

theorem norm_balance (A : List Nat) (c : Nat) :
    ((norm A c).1.sum + (norm A c).2) % 9 = (A.sum+c)%9 := by
  induction A generalizing c with
  | nil => simp [norm]
  | cons a A ih =>
    have h := ih ((a+c)/10)
    simp only [norm,List.sum_cons]
    omega

structure Ports where
  inlet : Int
  lo0 : Int
  lo1 : Int
  hi0 : Int
  hi1 : Int
  out : Int
  prefix0 : Bool
  prefix1 : Bool
  suffix0 : Bool
  suffix1 : Bool
  deriving DecidableEq

def flux (f : Ports) (a b : Fin 2) : Int :=
  (f.inlet + (if a.val=0 then f.lo0 else f.lo1) +
   (if b.val=0 then f.hi0 else f.hi1) - f.out - a.val - b.val) % 9

def portOK (f : Ports) (a b : Fin 2) : Bool :=
  (if a.val=0 then f.suffix0 else f.suffix1) &&
  (if b.val=0 then f.prefix0 else f.prefix1)

def ports : List Ports := [
  ⟨2,0,1,3,4,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨1,0,1,4,5,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,4,false,true,true,true⟩,
  ⟨0,4,5,1,2,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,1,2,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,17,true,false,true,true⟩,
  ⟨1,4,5,7,8,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨1,0,1,6,7,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨1,0,1,2,3,2,true,true,true,true⟩,
  ⟨0,4,5,0,0,4,true,false,true,true⟩,
  ⟨0,4,5,7,8,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,3,false,true,true,true⟩,
  ⟨1,0,1,3,4,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,4,true,false,true,true⟩,
  ⟨0,4,5,3,4,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨1,0,1,0,1,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,4,5,10,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,1,2,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,9,0,2,false,true,true,true⟩,
  ⟨1,4,5,0,0,4,true,false,true,true⟩,
  ⟨0,4,5,7,8,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,5,6,6,true,true,true,true⟩,
  ⟨0,4,5,0,0,4,true,false,true,true⟩,
  ⟨1,4,5,3,4,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,1,2,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,3,4,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,17,true,false,true,true⟩,
  ⟨2,0,1,7,8,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,7,8,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,4,false,true,true,true⟩,
  ⟨0,4,5,5,6,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,true,false,true,true⟩,
  ⟨2,0,1,4,5,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,16,true,false,true,true⟩,
  ⟨1,4,5,6,7,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,1,2,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,1,2,2,true,true,true,true⟩,
  ⟨0,4,5,0,0,4,true,false,true,true⟩,
  ⟨1,4,5,2,3,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,18,true,false,true,true⟩,
  ⟨2,0,1,8,9,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,4,false,true,true,true⟩,
  ⟨1,4,5,4,5,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,true,false,true,true⟩,
  ⟨2,0,1,5,6,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,5,6,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,1,2,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,true,false,true,true⟩,
  ⟨1,0,1,3,4,2,true,true,true,true⟩,
  ⟨0,4,5,0,0,4,false,true,true,true⟩,
  ⟨1,4,5,7,8,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,9,0,17,true,false,true,true⟩,
  ⟨1,4,5,0,0,4,false,true,true,true⟩,
  ⟨1,4,5,5,6,5,true,true,true,true⟩,
  ⟨0,10,11,0,0,10,false,true,true,true⟩,
  ⟨2,0,1,8,9,5,true,true,true,true⟩,
  ⟨1,10,11,0,0,10,false,true,true,true⟩,
  ⟨1,0,1,5,6,2,true,true,true,true⟩,
  ⟨1,4,5,0,0,13,true,false,true,true⟩
]

def offsets : List Int := [0, 0, 3, 0, 0, 1, 6, 2, 7, 0, 2, 0, 1, 0, 6, 6, 2, 1, 2, 0, 5, 0, 4, 1, 6, 0, 7, 1, 6, 8, 1, 0, 3, 8, 7, 0, 2, 6, 4, 8, 7, 0, 4, 0, 1, 3, 6, 0, 7, 1, 0, 0, 2, 1, 8, 0, 4, 0, 2, 8, 2, 8, 7, 1, 2, 8, 7, 0, 3, 0, 5, 8, 5, 0, 4, 1]

def row (t : Fin 76) : Ports := ports.getD t.val ⟨0,0,0,0,0,0,false,false,false,false⟩
def offset (t : Nat) : Int := offsets.getD (t % 76) 0

theorem exact_offsets : ∀ (t : Fin 76) (a b : Fin 2),
    portOK (row t) a b = true → flux (row t) a b = offset t.val := by
  decide +kernel

-- The balance form is what is obtained by summing both normalized lists,
-- with their selected fixed borders, and removing the two target borders.
theorem summed_step (t : Fin 76) (a b : Fin 2) (s z : Int)
    (hp : portOK (row t) a b = true)
    (h : z % 9 = (2*s + (row t).inlet +
      (if a.val=0 then (row t).lo0 else (row t).lo1) +
      (if b.val=0 then (row t).hi0 else (row t).hi1) - (row t).out - a.val - b.val) % 9) :
    z % 9 = (2*s+offset t.val)%9 := by
  have he := exact_offsets t a b hp
  unfold flux at he
  omega

def advance : Nat → Int → Int
  | 0,s => s%9
  | n+1,s => (2*advance n s + offset n)%9

theorem advance_mod (n : Nat) (s : Int) : advance n s = advance n (s%9) := by
  induction n with
  | zero => simp [advance]
  | succ n ih => simp only [advance,ih]

theorem lap_literal : ∀ s : Fin 9, advance 76 s.val = (7*(s.val : Int))%9 := by
  decide +kernel

theorem lap_formula (s : Int) : advance 76 s = (7*s)%9 := by
  have h0 : 0 ≤ s%9 := Int.emod_nonneg _ (by decide)
  have h9 : s%9 < 9 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 9 := ⟨(s%9).toNat, by omega⟩
  have hi : (i.val : Int) = s%9 := by dsimp [i]; omega
  rw [advance_mod 76 s, ← hi, lap_literal]
  omega

theorem recurrence_follows (S : Nat → Int) (base : Nat)
    (h : ∀ n, n < 76 → S (base+n+1)%9 = (2*S (base+n) + offset n)%9) :
    ∀ n, n ≤ 76 → S (base+n)%9 = advance n (S base) := by
  intro n
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    intro hn
    have he := h n (by omega)
    rw [show base+(n+1)=base+n+1 by omega, he]
    simp only [advance]
    have hprev := ih (by omega)
    omega

/-- A genuine two-lap scalar recurrence forces the same seam mass residue
at the two roots, and forces that root residue to be divisible by three. -/
theorem two_lap_root (S : Nat → Int)
    (h0 : ∀ n, n < 76 → S (0+n+1)%9 = (2*S (0+n)+offset n)%9)
    (h1 : ∀ n, n < 76 → S (76+n+1)%9 = (2*S (76+n)+offset n)%9)
    (hc : S 152 = S 0) :
    S 76 % 9 = S 0 % 9 ∧ S 0 % 3 = 0 := by
  have hA := recurrence_follows S 0 h0 76 (by decide)
  have hB := recurrence_follows S 76 h1 76 (by decide)
  rw [lap_formula] at hA hB
  simp only [Nat.zero_add] at hA
  change S 152 % 9 = (7*S 76)%9 at hB
  rw [hc] at hB
  omega

/-- Every phase in both laps has equal mod9 residue, even if the two
seam words differ; the mod3 residue is a fixed phase-dependent constant. -/
theorem two_lap_phases (S : Nat → Int)
    (h0 : ∀ n, n < 76 → S (0+n+1)%9 = (2*S (0+n)+offset n)%9)
    (h1 : ∀ n, n < 76 → S (76+n+1)%9 = (2*S (76+n)+offset n)%9)
    (hc : S 152 = S 0) :
    ∀ t, t ≤ 76 → S t % 9 = S (76+t)%9 ∧ S t %3 = (advance t 0)%3 := by
  have root := two_lap_root S h0 h1 hc
  intro t ht
  have hA := recurrence_follows S 0 h0 t ht
  have hB := recurrence_follows S 76 h1 t ht
  simp only [Nat.zero_add] at hA
  constructor
  · rw [hA,hB,advance_mod t (S 0),advance_mod t (S 76),root.1]
  · have hm : ∀ n, advance n (S 0)%3 = advance n 0%3 := by
      intro n
      induction n with
      | zero => simp only [advance]; omega
      | succ n ih => simp only [advance]; omega
    have h := hm t
    omega

#print axioms norm_balance
#print axioms exact_offsets
#print axioms summed_step
#print axioms lap_formula
#print axioms recurrence_follows
#print axioms two_lap_root
#print axioms two_lap_phases
end N152LapCharge
