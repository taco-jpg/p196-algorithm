import RunDerivativeOracle

namespace Fusion196.QCoefficientGrammar

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

def valueI (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => valueI d n + d n * 10^n

def shift (d : Nat → Int) (i : Nat) : Int :=
  if i = 0 then 0 else d (i-1)

def mirror (d : Nat → Int) (n i : Nat) : Int :=
  if i < n then d (n-1-i) else 0

theorem valueI_congr (d e : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → d i=e i) : valueI d n=valueI e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valueI]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem valueI_sub (d e : Nat → Int) (n : Nat) :
    valueI (fun i => d i - e i) n = valueI d n - valueI e n := by
  induction n with
  | zero => simp [valueI]
  | succ n ih =>
    simp only [valueI,ih,Int.sub_mul]
    omega

theorem valueI_shift (d : Nat → Int) (n : Nat) :
    valueI (shift d) (n+1)=10*valueI d n := by
  induction n with
  | zero => simp [valueI,shift]
  | succ n ih =>
    simp only [valueI] at ih ⊢
    rw [ih]
    have hn : n+1 ≠ 0 := by omega
    simp only [shift,if_neg hn,Nat.add_sub_cancel,Int.pow_succ,Int.mul_add]
    congr 1
    ac_rfl

def choose (n : Nat) (p : Nat → Int) (i : Nat) : Nat :=
  if i=n-1 then 1
  else if i ≤ n-2-i then 4
  else (4+p (i+1)).toNat

def Anti (p : Nat → Int) (n : Nat) : Prop :=
  ∀ j, j ≤ n → p (n-j) = -p j

theorem choose_bound {n : Nat} {p : Nat → Int} (_hn : 2 ≤ n)
    (hp : ∀ j, j ≤ n → -3 ≤ p j ∧ p j ≤ 3)
    {i : Nat} (hi : i<n) : choose n p i ≤ 7 := by
  unfold choose
  split
  · omega
  · split
    · omega
    · have h := hp (i+1) (by omega)
      omega

theorem choose_leading {n : Nat} (p : Nat → Int) :
    choose n p (n-1)=1 := by simp [choose]

theorem choose_unit {n : Nat} {p : Nat → Int} (hn : 2 ≤ n) :
    choose n p 0=4 := by
  unfold choose
  have h : 0 ≠ n-1 := by omega
  simp [h]

theorem choose_inner {n : Nat} {p : Nat → Int} (hn : 2 ≤ n)
    (ha : Anti p n)
    (hp : ∀ j, j ≤ n → -3 ≤ p j ∧ p j ≤ 3)
    {i : Nat} (hi : i+1<n) :
    (choose n p i : Int) - (choose n p (n-2-i) : Int)=p (i+1) := by
  let k := n-2-i
  have hk : k+1<n := by dsimp [k]; omega
  have hki : n-2-k=i := by dsimp [k]; omega
  have hpn : p (k+1) = - p (i+1) := by
    have h := ha (i+1) (by omega)
    have he : n-(i+1)=k+1 := by dsimp [k]; omega
    rw [← he]
    exact h
  have hi1 : i≠n-1 := by omega
  have hk1 : k≠n-1 := by omega
  change (choose n p i : Int) - (choose n p k : Int)=p (i+1)
  unfold choose
  rw [if_neg hi1, if_neg hk1, hki]
  change (↑(if i ≤ k then 4 else (4+p (i+1)).toNat) : Int) -
      (↑(if k ≤ i then 4 else (4+p (k+1)).toNat) : Int) = p (i+1)
  rcases Nat.lt_trichotomy i k with hlt|heq|hgt
  · rw [if_pos (by omega : i ≤ k), if_neg (by omega : ¬ k ≤ i)]
    have h := hp (k+1) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 4+p (k+1))]
    omega
  · rw [if_pos (by omega : i ≤ k), if_pos (by omega : k ≤ i)]
    rw [← heq] at hpn
    omega
  · rw [if_neg (by omega : ¬ i ≤ k), if_pos (by omega : k ≤ i)]
    have h := hp (i+1) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 4+p (i+1))]
    omega

theorem grammar_exists {n : Nat} {p : Nat → Int} (hn : 2 ≤ n)
    (ha : Anti p n)
    (hp : ∀ j, j ≤ n → -3 ≤ p j ∧ p j ≤ 3)
    (h0 : p 0 = -1) (hnp : p n = 1) :
    ∃ d : Nat → Nat,
      d (n-1)=1 ∧ d 0=4 ∧ (∀ i, i<n → d i≤7) ∧
      (∀ i, i≤n →
        shift (fun j => (d j : Int)) i -
        mirror (fun j => (d j : Int)) n i = p i) := by
  refine ⟨choose n p,choose_leading p,choose_unit hn,fun i hi => choose_bound hn hp hi,?_⟩
  intro i hi
  by_cases hz : i=0
  · subst i
    simp only [shift,mirror,if_pos (by omega : 0<n),if_pos rfl,
      Nat.sub_zero,choose_leading,h0]
    simp
  · by_cases htop : i=n
    · subst i
      simp only [shift,mirror,if_neg (by omega : n≠0),
        if_neg (by omega : ¬n<n),choose_leading,hnp]
      decide
    · have hinner : (i-1)+1<n := by omega
      have he : n-1-i=n-2-(i-1) := by omega
      have hei : (i-1)+1=i := by omega
      simp only [shift,mirror,if_neg hz,if_pos (by omega : i<n),he]
      rw [← hei]
      exact choose_inner hn ha hp hinner

theorem grammar_value {n : Nat} {p : Nat → Int} (hn : 2 ≤ n)
    (ha : Anti p n)
    (hp : ∀ j, j ≤ n → -3 ≤ p j ∧ p j ≤ 3)
    (h0 : p 0=-1) (hnp : p n=1) :
    ∃ d : Nat → Nat,
      d (n-1)=1 ∧ d 0=4 ∧ (∀ i, i<n → d i≤7) ∧
      10*valueI (fun j => (d j : Int)) n -
       valueI (mirror (fun j => (d j : Int)) n) n = valueI p (n+1) := by
  obtain ⟨d,hd1,hd0,hdb,hcoeff⟩:=grammar_exists hn ha hp h0 hnp
  refine ⟨d,hd1,hd0,hdb,?_⟩
  let di : Nat → Int := fun j => d j
  have he:=valueI_congr (fun i=>shift di i-mirror di n i) p (n+1)
    (fun i hi=>hcoeff i (by omega))
  rw [valueI_sub,valueI_shift] at he
  have hmirror : valueI (mirror di n) (n+1)=valueI (mirror di n) n := by
    simp [valueI,mirror]
  rw [hmirror] at he
  exact he

#print axioms grammar_value
end Fusion196.QCoefficientGrammar
namespace Fusion196.QCoefficientGrammar

def spike (i : Nat) (a : Int) (j : Nat) : Int := if j=i then a else 0

def qcoef (u i : Nat) : Int :=
  spike 0 (-1) i + spike 1 (-2) i +
  spike u 3 i + spike (u+1) 3 i +
  spike (2*u) (-3) i + spike (2*u+1) (-3) i +
  spike (3*u) 2 i + spike (3*u+1) 1 i

theorem anti_qcoef (u : Nat) (hu : 4≤u) : Anti (qcoef u) (3*u+1) := by
  intro j hj
  by_cases h0 : j=(0)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_pos (by omega : 3*u+1-j=(3*u+1)),
      if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h1 : j=(1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_pos (by omega : 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h2 : j=(u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_pos (by omega : 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_pos (by omega : j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h3 : j=(u+1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_pos (by omega : 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_pos (by omega : j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h4 : j=(2*u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_pos (by omega : 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_pos (by omega : j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h5 : j=(2*u+1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_pos (by omega : 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_pos (by omega : j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h6 : j=(3*u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_pos (by omega : 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_pos (by omega : j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h7 : j=(3*u+1)
  · simp only [qcoef,spike]
    rw [if_pos (by omega : 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_pos (by omega : j=(3*u+1))]
    decide
  simp only [qcoef,spike]
  rw [if_neg (by omega : ¬ 3*u+1-j=(0)),
      if_neg (by omega : ¬ 3*u+1-j=(1)),
      if_neg (by omega : ¬ 3*u+1-j=(u)),
      if_neg (by omega : ¬ 3*u+1-j=(u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u)),
      if_neg (by omega : ¬ 3*u+1-j=(2*u+1)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u)),
      if_neg (by omega : ¬ 3*u+1-j=(3*u+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
  decide

theorem bound_qcoef (u : Nat) (hu : 4≤u) (j : Nat)
    (_hj : j≤3*u+1) : -3≤qcoef u j ∧ qcoef u j≤3 := by
  by_cases h0 : j=(0)
  · simp only [qcoef,spike]
    rw [if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h1 : j=(1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h2 : j=(u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_pos (by omega : j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h3 : j=(u+1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_pos (by omega : j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h4 : j=(2*u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_pos (by omega : j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h5 : j=(2*u+1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_pos (by omega : j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h6 : j=(3*u)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_pos (by omega : j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
    decide
  by_cases h7 : j=(3*u+1)
  · simp only [qcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_pos (by omega : j=(3*u+1))]
    decide
  simp only [qcoef,spike]
  rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(u+1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(2*u+1)),
      if_neg (by omega : ¬ j=(3*u)),
      if_neg (by omega : ¬ j=(3*u+1))]
  decide

theorem valueI_add (d e : Nat → Int) (n : Nat) :
    valueI (fun i=>d i+e i) n=valueI d n+valueI e n := by
  induction n with
  | zero => simp [valueI]
  | succ n ih =>
    simp only [valueI,ih,Int.add_mul]
    omega

theorem valueI_spike (i n : Nat) (a : Int) :
    valueI (spike i a) n = if i<n then a*10^i else 0 := by
  induction n with
  | zero => simp [valueI]
  | succ n ih =>
    by_cases hlt : i<n
    · simp [valueI,ih,spike,hlt,show n≠i by omega,show i<n+1 by omega]
    · by_cases he : i=n
      · subst i; simp [valueI,ih,spike]
      · simp [valueI,ih,spike,hlt,show n≠i by omega,show ¬i<n+1 by omega]

theorem qcoef_value (u : Nat) (hu : 4≤u) :
    valueI (qcoef u) (3*u+2) =
      (10^(3*u+1):Int)+2*10^(3*u)-3*10^(2*u+1)-3*10^(2*u)+
      3*10^(u+1)+3*10^u-2*10-1 := by
  unfold qcoef
  simp only [valueI_add,valueI_spike]
  rw [if_pos (by omega : (0)<3*u+2),
    if_pos (by omega : (1)<3*u+2),
    if_pos (by omega : (u)<3*u+2),
    if_pos (by omega : (u+1)<3*u+2),
    if_pos (by omega : (2*u)<3*u+2),
    if_pos (by omega : (2*u+1)<3*u+2),
    if_pos (by omega : (3*u)<3*u+2),
    if_pos (by omega : (3*u+1)<3*u+2)]
  simp only [Int.pow_succ,Int.pow_zero,Int.mul_one]
  omega

theorem qgrammar (u : Nat) (hu : 4≤u) :
    ∃ d : Nat → Nat,
      d (3*u)=1 ∧ d 0=4 ∧ (∀ i, i<3*u+1 → d i≤7) ∧
      10*valueI (fun j => (d j : Int)) (3*u+1) -
        valueI (mirror (fun j => (d j : Int)) (3*u+1)) (3*u+1) =
      (10^(3*u+1):Int)+2*10^(3*u)-3*10^(2*u+1)-3*10^(2*u)+
      3*10^(u+1)+3*10^u-2*10-1 := by
  obtain ⟨d,h1,h0,hb,hv⟩:=grammar_value (n:=3*u+1) (p:=qcoef u)
    (by omega) (anti_qcoef u hu) (bound_qcoef u hu)
    (by simp only [qcoef,spike]; rw [if_neg (by omega : ¬ 0=(1)), if_neg (by omega : ¬ 0=(u)), if_neg (by omega : ¬ 0=(u+1)), if_neg (by omega : ¬ 0=(2*u)), if_neg (by omega : ¬ 0=(2*u+1)), if_neg (by omega : ¬ 0=(3*u)), if_neg (by omega : ¬ 0=(3*u+1))]; decide)
    (by simp only [qcoef,spike]; rw [if_neg (by omega : ¬ 3*u+1=(0)), if_neg (by omega : ¬ 3*u+1=(1)), if_neg (by omega : ¬ 3*u+1=(u)), if_neg (by omega : ¬ 3*u+1=(u+1)), if_neg (by omega : ¬ 3*u+1=(2*u)), if_neg (by omega : ¬ 3*u+1=(2*u+1)), if_neg (by omega : ¬ 3*u+1=(3*u))]; decide)
  refine ⟨d,?_,h0,hb,?_⟩
  · simpa using h1
  · rw [hv]
    exact qcoef_value u hu

#print axioms qgrammar
end Fusion196.QCoefficientGrammar

namespace Fusion196.QCoefficientGrammar

def liftAnti (n : Nat) (p : Nat → Int) (i : Nat) : Int :=
  if i=0 ∨ i=n+1 then 0 else -p (i-1)

theorem reciprocal_grammar {n : Nat} {p : Nat → Int} (hn : 2≤n)
    (ha : Anti p (n-1))
    (hp : ∀ j, j<n → -3≤p j ∧ p j≤3) (h0 : p 0=1) :
    ∃ d : Nat → Nat,
      d 0=4 ∧ d (n-1)=5 ∧ (∀ i, i<n → d i≤7) ∧
      valueI (mirror (fun j => (d j : Int)) n) n -
        valueI (fun j => (d j : Int)) n = valueI p n := by
  let v := liftAnti n p
  have hva : Anti v (n+1) := by
    intro j hj
    by_cases h0j : j=0
    · subst j; simp [v,liftAnti]
    by_cases hnj : j=n+1
    · subst j; simp [v,liftAnti]
    have hk : n+1-j≠0 ∧ n+1-j≠n+1 := by omega
    have he : n+1-j-1=n-1-(j-1) := by omega
    simp only [v,liftAnti,if_neg (by omega : ¬(j=0 ∨ j=n+1)),
      if_neg (by omega : ¬(n+1-j=0 ∨ n+1-j=n+1)),he]
    rw [ha (j-1) (by omega)]
  have hvb : ∀ j, j≤n+1 → -3≤v j ∧ v j≤3 := by
    intro j hj
    by_cases he : j=0 ∨ j=n+1
    · simp [v,liftAnti,he]
    · have h := hp (j-1) (by omega)
      simp only [v,liftAnti,if_neg he]
      omega
  let d := choose (n+1) v
  have hd0 : d 0=4 := choose_unit (by omega)
  have htop : p (n-1)=-1 := by
    have h:=ha 0 (by omega)
    simpa [h0] using h
  have hdn : d (n-1)=5 := by
    have h1 : n-1≠n+1-1 := by omega
    have h2 : ¬n-1≤n+1-2-(n-1) := by omega
    have h3 : n-1+1=n := by omega
    unfold d choose
    rw [if_neg h1,if_neg h2,h3]
    simp [v,liftAnti,show n≠0 by omega,show n≠n+1 by omega,htop]
  refine ⟨d,hd0,hdn,fun i hi=>choose_bound (by omega : 2≤n+1) hvb (by omega),?_⟩
  have he := valueI_congr (fun i=>mirror (fun j=>(d j:Int)) n i-(d i:Int)) p n (fun i hi=>by
    have h:=choose_inner (by omega : 2≤n+1) hva hvb (i:=i) (by omega)
    have hEq : n+1-2-i=n-1-i := by omega
    simp only [hEq] at h
    change (d i:Int)-(d (n-1-i):Int) = v (i+1) at h
    simp [v,liftAnti,show i+1≠n+1 by omega] at h
    simp only [mirror,if_pos hi]
    omega)
  rwa [valueI_sub] at he

#print axioms reciprocal_grammar
end Fusion196.QCoefficientGrammar

namespace Fusion196.QCoefficientGrammar

def ncoef (u i : Nat) : Int :=
  spike (0) (1) i + spike (u-1) (-1) i + spike (u) (-1) i + spike (2*u-1) (1) i + spike (2*u) (1) i + spike (3*u-1) (-1) i

theorem anti_ncoef (u : Nat) (hu : 4≤u) : Anti (ncoef u) (3*u-1) := by
  intro j hj
  by_cases h0 : j=(0)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_pos (by omega : 3*u-1-j=(3*u-1)),
      if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h1 : j=(u-1)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_pos (by omega : 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h2 : j=(u)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_pos (by omega : 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_pos (by omega : j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h3 : j=(2*u-1)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_pos (by omega : 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_pos (by omega : j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h4 : j=(2*u)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_pos (by omega : 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_pos (by omega : j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h5 : j=(3*u-1)
  · simp only [ncoef,spike]
    rw [if_pos (by omega : 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_pos (by omega : j=(3*u-1))]
    decide
  simp only [ncoef,spike]
  rw [if_neg (by omega : ¬ 3*u-1-j=(0)),
      if_neg (by omega : ¬ 3*u-1-j=(u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(u)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u-1)),
      if_neg (by omega : ¬ 3*u-1-j=(2*u)),
      if_neg (by omega : ¬ 3*u-1-j=(3*u-1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
  decide

theorem bound_ncoef (u : Nat) (hu : 4≤u) (j : Nat)
    (_hj : j<3*u) : -3≤ncoef u j ∧ ncoef u j≤3 := by
  by_cases h0 : j=(0)
  · simp only [ncoef,spike]
    rw [if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h1 : j=(u-1)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h2 : j=(u)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_pos (by omega : j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h3 : j=(2*u-1)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_pos (by omega : j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h4 : j=(2*u)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_pos (by omega : j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
    decide
  by_cases h5 : j=(3*u-1)
  · simp only [ncoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_pos (by omega : j=(3*u-1))]
    decide
  simp only [ncoef,spike]
  rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(u-1)),
      if_neg (by omega : ¬ j=(u)),
      if_neg (by omega : ¬ j=(2*u-1)),
      if_neg (by omega : ¬ j=(2*u)),
      if_neg (by omega : ¬ j=(3*u-1))]
  decide

theorem ncoef_value (u : Nat) (hu : 4≤u) :
    valueI (ncoef u) (3*u) =
      1-(10:Int)^(u-1)-10^u+10^(2*u-1)+10^(2*u)-10^(3*u-1) := by
  unfold ncoef
  simp only [valueI_add,valueI_spike]
  rw [if_pos (by omega : (0)<3*u),
    if_pos (by omega : (u-1)<3*u),
    if_pos (by omega : (u)<3*u),
    if_pos (by omega : (2*u-1)<3*u),
    if_pos (by omega : (2*u)<3*u),
    if_pos (by omega : (3*u-1)<3*u)]
  simp only [Int.pow_zero,Int.mul_one]
  omega

theorem ngrammar (u : Nat) (hu : 4≤u) :
    ∃ d : Nat → Nat,
      d (3*u-1)=5 ∧ d 0=4 ∧ (∀ i, i<3*u → d i≤7) ∧
      valueI (mirror (fun j => (d j : Int)) (3*u)) (3*u) -
        valueI (fun j => (d j : Int)) (3*u) =
      1-(10:Int)^(u-1)-10^u+10^(2*u-1)+10^(2*u)-10^(3*u-1) := by
  obtain ⟨d,h0,h1,hb,hv⟩:=reciprocal_grammar (n:=3*u) (p:=ncoef u)
    (by omega) (anti_ncoef u hu) (bound_ncoef u hu)
    (by simp only [ncoef,spike]; rw [if_neg (by omega : ¬ 0=(u-1)), if_neg (by omega : ¬ 0=(u)), if_neg (by omega : ¬ 0=(2*u-1)), if_neg (by omega : ¬ 0=(2*u)), if_neg (by omega : ¬ 0=(3*u-1))]; decide)
  exact ⟨d,h1,h0,hb,hv.trans (ncoef_value u hu)⟩

#print axioms ngrammar
end Fusion196.QCoefficientGrammar

namespace Fusion196.QCoefficientGrammar
open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.RunDerivativeOracle

theorem valueI_nat (d : Nat → Nat) (n : Nat) :
    valueI (fun j => (d j : Int)) n = (value d n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [valueI,value,ih,Int.natCast_pow]

theorem valueI_rev (d : Nat → Nat) (n : Nat) (hd : ∀ i,i<n→d i≤9) :
    valueI (mirror (fun j=>(d j:Int)) n) n = (paddedReverse n (value d n) : Int) := by
  rw [reverse_value d n hd,←valueI_nat]
  apply valueI_congr
  intro i hi
  simp [mirror,reflected,hi]

theorem value_unit (d:Nat→Nat) (n:Nat) (hn:0<n) :
    value d n % 10 = d 0 % 10 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [value]
    | succ n =>
      rw [value,Nat.add_mod,ih (by omega)]
      have hz : d (n+1)*10^(n+1)%10=0 := by rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left]
      rw [hz]
      simp

theorem grammar_C (n : Nat) (d : Nat→Nat) (hn:2≤n)
    (h0:d 0=4) (hd:∀i,i<n→d i≤7) :
    0<value d n+1 ∧ value d n+1<10^n ∧ (value d n+1)%10≠0 := by
  have hv:=value_lt_ten_pow d n (fun i hi=>by have h:=hd i hi;omega)
  have hm:=value_unit d n (by omega)
  rw [h0] at hm
  have hpow:10^n%10=0 := by
    cases n with
    | zero=>omega
    | succ n=>simp [Nat.pow_succ]
  have hdiv: value d n+1<10^n := by
    by_cases h:value d n+1<10^n
    · exact h
    · have he:value d n+1=10^n:=by omega
      have he2:=congrArg (fun z:Nat=>z%10) he
      simp [Nat.add_mod,hm,hpow] at he2
  exact ⟨by omega,hdiv,by simp [Nat.add_mod,hm]⟩

theorem qgrammar_C (u:Nat) (hu:4≤u) :
    ∃ C:Nat, 0<C ∧ C<10^(3*u+1) ∧ C%10≠0 ∧
      10*C+Phi (3*u+1) C=(10^(2*u)-10^u+1)*11*(2*10^u-1) := by
  obtain ⟨d,_,h0,hb,hv⟩:=qgrammar u hu
  let V := value d (3*u+1)
  let C := V+1
  have hc:=grammar_C _ d (by omega) h0 hb
  refine ⟨C,hc.1,hc.2.1,hc.2.2,?_⟩
  have hb9 : ∀ i,i<3*u+1→d i≤9:=fun i hi=>by have h:=hb i hi;omega
  rw [valueI_nat,valueI_rev _ _ hb9] at hv
  have hrev : paddedReverse (3*u+1) V<10^(3*u+1):=by
    rw [reverse_value d _ hb9]
    apply value_lt_ten_pow
    intro i hi
    exact hb9 _ (by omega)
  have hq : (10:Int)^(2*u) = 10^u*10^u := by
    have h : (10:Nat)^(2*u)=10^u*10^u := by rw [←Nat.pow_add,show u+u=2*u by omega]
    exact (by simpa only [Int.natCast_pow,Int.natCast_mul] using congrArg (fun x:Nat=>(x:Int)) h)
  have ht : (10:Int)^(3*u) = 10^u*10^u*10^u := by
    have h : (10:Nat)^(3*u)=10^u*10^u*10^u := by rw [←Nat.pow_add,←Nat.pow_add,show u+u+u=3*u by omega]
    exact (by simpa only [Int.natCast_pow,Int.natCast_mul] using congrArg (fun x:Nat=>(x:Int)) h)
  have hbq : (10^(3*u+1):Int)=10^u*10^u*10^u*10 := by rw [Int.pow_succ,ht]
  have hq1 : (10^(2*u+1):Int)=10^u*10^u*10 := by rw [Int.pow_succ,hq]
  have hu1 : (10^(u+1):Int)=10^u*10 := Int.pow_succ 10 u
  have hqN : 10^u ≤ (10^(2*u):Nat) := Nat.pow_le_pow_right (by decide) (by omega)
  have huN : 1≤(10^u:Nat) := Nat.pow_pos (by decide)
  change 10*(V+1)+(10^(3*u+1)-paddedReverse (3*u+1) V)=_ 
  apply Int.ofNat_inj.mp
  simp only [Int.ofNat_add,Int.ofNat_mul]
  rw [Int.ofNat_sub (by omega : paddedReverse (3*u+1) V≤10^(3*u+1)),Int.ofNat_sub hqN,
    Int.ofNat_sub (by omega : 1≤2*10^u)]
  simp only [Int.natCast_pow,Int.ofNat_mul,Int.ofNat_add] at *
  change 10*(V:Int)- (paddedReverse (3*u+1) V:Int)=_ at hv
  change 10*((V:Int)+1)+(10^(3*u+1)-(paddedReverse (3*u+1) V:Int))=
    (10^(2*u)-10^u+1)*11*(2*10^u-1)
  rw [hbq,hq1,ht,hq,hu1] at hv
  rw [hbq,hq]
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub]
  have hJ : (10:Int)^u*10^u*11*(2*10^u)=22*(10^u*10^u*10^u) := by
    calc
      (10:Int)^u*10^u*11*(2*10^u) = (11*2)*(10^u*10^u*10^u) := by ac_rfl
      _ = 22*(10^u*10^u*10^u) := rfl
  have hK : (10:Int)^u*11*(2*10^u)=22*(10^u*10^u) := by
    calc
      (10:Int)^u*11*(2*10^u) = (11*2)*(10^u*10^u) := by ac_rfl
      _ = 22*(10^u*10^u) := rfl
  rw [hJ,hK]
  omega

#print axioms qgrammar_C
end Fusion196.QCoefficientGrammar

namespace Fusion196.QCoefficientGrammar
open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.RunDerivativeOracle

theorem ipow_add10 (a b:Nat) : (10:Int)^(a+b)=10^a*10^b := by
  have h := Nat.pow_add 10 a b
  simpa only [Int.natCast_pow,Int.natCast_mul] using congrArg (fun x:Nat=>(x:Int)) h

theorem ngrammar_C (u:Nat) (hu:4≤u) :
    ∃ C:Nat, 0<C ∧ C<10^(3*u) ∧ C%10≠0 ∧
      C+Phi (3*u) C=11*10^(u-1)*(10^(2*u)-10^u+1) := by
  obtain ⟨d,_,h0,hb,hv⟩:=ngrammar u hu
  let V := value d (3*u)
  let C := V+1
  have hc := grammar_C _ d (by omega) h0 hb
  refine ⟨C,hc.1,hc.2.1,hc.2.2,?_⟩
  have hb9 : ∀ i,i<3*u→d i≤9:=fun i hi=>by have h:=hb i hi;omega
  rw [valueI_nat,valueI_rev _ _ hb9] at hv
  have hrev : paddedReverse (3*u) V<10^(3*u):=by
    rw [reverse_value d _ hb9]
    apply value_lt_ten_pow
    intro i hi
    exact hb9 _ (by omega)
  have hqN : 10^u ≤ (10^(2*u):Nat) := Nat.pow_le_pow_right (by decide) (by omega)
  change V+1+(10^(3*u)-paddedReverse (3*u) V)=_
  apply Int.ofNat_inj.mp
  simp only [Int.ofNat_add,Int.ofNat_mul]
  rw [Int.ofNat_sub (by omega : paddedReverse (3*u) V≤10^(3*u)), Int.ofNat_sub hqN]
  simp only [Int.natCast_pow,Int.ofNat_mul,Int.ofNat_add] at *
  change (paddedReverse (3*u) V:Int)-(V:Int)=_ at hv
  change (V:Int)+1+(10^(3*u)-(paddedReverse (3*u) V:Int))=
    11*10^(u-1)*(10^(2*u)-10^u+1)
  have h3 : (10:Int)^(3*u)=10^(3*u-1)*10 := by rw [←Int.pow_succ,show 3*u-1+1=3*u by omega]
  have h2 : (10:Int)^(2*u)=10^(2*u-1)*10 := by rw [←Int.pow_succ,show 2*u-1+1=2*u by omega]
  have h1 : (10:Int)^u=10^(u-1)*10 := by rw [←Int.pow_succ,show u-1+1=u by omega]
  have hM2 : (10:Int)^(u-1)*10^u=10^(2*u-1) := by rw [←ipow_add10,show u-1+u=2*u-1 by omega]
  have hM3 : (10:Int)^(u-1)*10^(2*u)=10^(3*u-1) := by rw [←ipow_add10,show u-1+2*u=3*u-1 by omega]
  simp only [Int.mul_add,Int.mul_sub]
  have hM2' : 11*(10:Int)^(u-1)*10^u=11*10^(2*u-1) := by rw [Int.mul_assoc,hM2]
  have hM3' : 11*(10:Int)^(u-1)*10^(2*u)=11*10^(3*u-1) := by rw [Int.mul_assoc,hM3]
  rw [hM2',hM3',h3]
  rw [h1,h2] at hv
  omega

#print axioms ngrammar_C
end Fusion196.QCoefficientGrammar

namespace Fusion196.QCoefficientGrammar
open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.RunDerivativeOracle

def smallcoef (a i:Nat):Int :=
  spike 0 (-1) i + spike 1 (-2) i + spike a 2 i + spike (a+1) 1 i

theorem smallcoef_anti (a:Nat) (ha:2≤a) : Anti (smallcoef a) (a+1) := by
  intro j hj
  by_cases h0 : j=(0)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ a+1-j=(0)),
      if_neg (by omega : ¬ a+1-j=(1)),
      if_neg (by omega : ¬ a+1-j=(a)),
      if_pos (by omega : a+1-j=(a+1)),
      if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h1 : j=(1)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ a+1-j=(0)),
      if_neg (by omega : ¬ a+1-j=(1)),
      if_pos (by omega : a+1-j=(a)),
      if_neg (by omega : ¬ a+1-j=(a+1)),
      if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h2 : j=(a)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ a+1-j=(0)),
      if_pos (by omega : a+1-j=(1)),
      if_neg (by omega : ¬ a+1-j=(a)),
      if_neg (by omega : ¬ a+1-j=(a+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_pos (by omega : j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h3 : j=(a+1)
  · simp only [smallcoef,spike]
    rw [if_pos (by omega : a+1-j=(0)),
      if_neg (by omega : ¬ a+1-j=(1)),
      if_neg (by omega : ¬ a+1-j=(a)),
      if_neg (by omega : ¬ a+1-j=(a+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_pos (by omega : j=(a+1))]
    decide
  simp only [smallcoef,spike]
  rw [if_neg (by omega : ¬ a+1-j=(0)),
      if_neg (by omega : ¬ a+1-j=(1)),
      if_neg (by omega : ¬ a+1-j=(a)),
      if_neg (by omega : ¬ a+1-j=(a+1)),
      if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
  decide

theorem smallcoef_bound (a : Nat) (ha : 2≤a) (j : Nat)
    (_hj : j≤a+1) : -3≤smallcoef a j ∧ smallcoef a j≤3 := by
  by_cases h0 : j=(0)
  · simp only [smallcoef,spike]
    rw [if_pos (by omega : j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h1 : j=(1)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_pos (by omega : j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h2 : j=(a)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_pos (by omega : j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
    decide
  by_cases h3 : j=(a+1)
  · simp only [smallcoef,spike]
    rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_pos (by omega : j=(a+1))]
    decide
  simp only [smallcoef,spike]
  rw [if_neg (by omega : ¬ j=(0)),
      if_neg (by omega : ¬ j=(1)),
      if_neg (by omega : ¬ j=(a)),
      if_neg (by omega : ¬ j=(a+1))]
  decide

theorem smallcoef_value (a:Nat) (ha:2≤a) :
    valueI (smallcoef a) (a+2) = (10:Int)^(a+1)+2*10^a-21 := by
  unfold smallcoef
  simp only [valueI_add,valueI_spike]
  rw [if_pos (by omega : (0)<a+2),
    if_pos (by omega : (1)<a+2),
    if_pos (by omega : (a)<a+2),
    if_pos (by omega : (a+1)<a+2)]
  simp only [Int.pow_succ,Int.pow_zero,Int.mul_one]
  omega

theorem smallgrammar (a:Nat) (ha:2≤a) :
    ∃ C:Nat, 0<C ∧ C<10^(a+1) ∧ C%10≠0 ∧
      10*C+Phi (a+1) C=11*(2*10^a-1) := by
  obtain ⟨d,_,h0,hb,hv⟩:=grammar_value (n:=a+1) (p:=smallcoef a)
    (by omega) (smallcoef_anti a ha) (smallcoef_bound a ha)
    (by simp only [smallcoef,spike]; rw [if_neg (by omega : ¬ 0=(1)), if_neg (by omega : ¬ 0=(a)), if_neg (by omega : ¬ 0=(a+1))]; decide)
    (by simp only [smallcoef,spike]; rw [if_neg (by omega : ¬ a+1=(0)), if_neg (by omega : ¬ a+1=(1)), if_neg (by omega : ¬ a+1=(a))]; decide)
  rw [smallcoef_value a ha] at hv
  let V := value d (a+1)
  let C := V+1
  have hc:=grammar_C _ d (by omega) h0 hb
  refine ⟨C,hc.1,hc.2.1,hc.2.2,?_⟩
  have hb9 : ∀ i,i<a+1→d i≤9:=fun i hi=>by have h:=hb i hi;omega
  rw [valueI_nat,valueI_rev _ _ hb9] at hv
  have hrev : paddedReverse (a+1) V<10^(a+1):=by
    rw [reverse_value d _ hb9]
    apply value_lt_ten_pow
    intro i hi
    exact hb9 _ (by omega)
  have hpos : 0<(10^a:Nat):=Nat.pow_pos (by decide)
  change 10*(V+1)+(10^(a+1)-paddedReverse (a+1) V)=_
  apply Int.ofNat_inj.mp
  simp only [Int.ofNat_add,Int.ofNat_mul]
  rw [Int.ofNat_sub (by omega : paddedReverse (a+1) V≤10^(a+1)),
    Int.ofNat_sub (by omega : 1≤2*10^a)]
  simp only [Int.natCast_pow,Int.ofNat_mul,Int.ofNat_add] at *
  change 10*(V:Int)-(paddedReverse (a+1) V:Int)=_ at hv
  change 10*((V:Int)+1)+(10^(a+1)-(paddedReverse (a+1) V:Int))=11*(2*10^a-1)
  rw [Int.pow_succ] at hv ⊢
  omega

#print axioms smallgrammar
end Fusion196.QCoefficientGrammar
