import Lean
set_option autoImplicit false
set_option warningAsError true
/-!
A forward compatibility restriction for switching a carry-free retained
positive rank u to a higher even negative stride r with a symmetric
signed residue mask. The physical reduction from the original decimal
digits is explained separately in the checkpoint note; the cyclic
equation is an explicit hypothesis here.

The Run24 mask conclusion concerns the selected odd-spike total
2(k+1) at r=14+8k. Neither theorem establishes an actual return or a
finite decimal Lychrel seed, nor excludes a non-carry-free transition.
-/
namespace Fusion196.ForwardStrideCharge

/-- Exact finite sum over one arithmetic-progression cycle. -/
def cycSum (f : Int → Int) (g j : Int) : Nat → Int
  | 0 => 0
  | n+1 => f j + cycSum f g (j+g) n

private theorem sum_congr (f h : Int→Int) (g j : Int) (n : Nat)
    (he : ∀ i, f i=h i) :
    cycSum f g j n=cycSum h g j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [cycSum, he, ih]

private theorem sum_add (f h : Int→Int) (g j : Int) (n : Nat) :
    cycSum (fun i=>f i+h i) g j n=cycSum f g j n+cycSum h g j n := by
  induction n generalizing j with
  | zero => simp [cycSum]
  | succ n ih =>
      simp only [cycSum,ih]
      omega

private theorem sum_sub (f h : Int→Int) (g j : Int) (n : Nat) :
    cycSum (fun i=>f i-h i) g j n=cycSum f g j n-cycSum h g j n := by
  induction n generalizing j with
  | zero => simp [cycSum]
  | succ n ih =>
      simp only [cycSum,ih]
      omega

private theorem sum_scale (a : Int) (f : Int→Int) (g j : Int) (n : Nat) :
    cycSum (fun i=>a*f i) g j n=a*cycSum f g j n := by
  induction n generalizing j with
  | zero => simp [cycSum]
  | succ n ih =>
      simp only [cycSum,ih,Int.mul_add]

private theorem sum_translate_sub (f : Int→Int) (g j a : Int) (n : Nat) :
    cycSum (fun i=>f (i-a)) g j n=cycSum f g (j-a) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
      simp only [cycSum,ih]
      rw [show j+g-a=j-a+g by omega]

private theorem sum_shift (f : Int→Int) (g j : Int) (n : Nat) :
    cycSum f g (j+g) n + f j =
      cycSum f g j n + f (j+(n:Int)*g) := by
  induction n generalizing j with
  | zero => simp [cycSum]
  | succ n ih =>
      simp only [cycSum]
      have he : ((n+1:Nat):Int)=(n:Int)+1 := by omega
      rw [he,Int.add_mul,Int.one_mul]
      have hx := ih (j+g)
      rw [show j+g+(n:Int)*g=j+(n:Int)*g+g by omega] at hx
      rw [show j+((n:Int)*g+g)=j+(n:Int)*g+g by omega]
      omega

private theorem sum_shift_one (f : Int→Int) (g j : Int) (n : Nat)
    (hp : ∀ i, f (i+(n:Int)*g)=f i) :
    cycSum f g (j+g) n=cycSum f g j n := by
  have h := sum_shift f g j n
  rw [hp] at h
  omega

private theorem sum_shift_many (f : Int→Int) (g j : Int) (n t : Nat)
    (hp : ∀ i, f (i+(n:Int)*g)=f i) :
    cycSum f g (j+(t:Int)*g) n=cycSum f g j n := by
  induction t with
  | zero => simp
  | succ t ih =>
      have he : ((t+1:Nat):Int)=(t:Int)+1 := by omega
      rw [he,Int.add_mul,Int.one_mul,←Int.add_assoc]
      rw [sum_shift_one f g (j+(t:Int)*g) n hp,ih]

private theorem sum_shift_back (f : Int→Int) (g j u : Int) (n t : Nat)
    (hU : u=(t:Int)*g) (hp : ∀ i, f (i+(n:Int)*g)=f i) :
    cycSum f g (j-u) n=cycSum f g j n := by
  have h := sum_shift_many f g (j-u) n t hp
  rw [←hU,show j-u+u=j by omega] at h
  exact h.symm

def sign (j : Int) : Int := if j%2=0 then 1 else -1

private theorem sign_even_shift (j r : Int) (hr : r%2=0) :
    sign (j+r)=sign j := by
  unfold sign
  split <;> split <;> omega

private theorem sign_odd_shift (j g : Int) (hg : g%2=1) :
    sign (j+g) = -sign j := by
  unfold sign
  split <;> split <;> omega

private theorem sum_sign_zero (g j : Int) (hg : g%2=1) (k : Nat) :
    cycSum sign g j (2*k)=0 := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega]
      change sign j + (sign (j+g) + cycSum sign g (j+g+g) (2*k))=0
      rw [ih (j+g+g),sign_odd_shift j g hg]
      omega

/-- Exact necessary charge compatibility of the cyclic folded equation.
For physical application P is the residue-folded reflected quotient raw
tape and e the signed mask. The original-word embedding is an explicit
separate paper hypothesis, not hidden in this algebraic lemma. -/
theorem charge_neighbour_equal
    (P e : Int→Int) (g r u : Int) (n t k : Nat)
    (hg : g%2=1) (hr : r%2=0) (hu : u%2=1)
    (hR : r=(n:Int)*g) (hU : u=(t:Int)*g) (hn : n=2*k)
    (hP : ∀ j, P (j+r)=P j) (_he : ∀ j, e (j+r)=e j)
    (hEq : ∀ j, P j+P (j-u)=18+9*(e j+e (j-1)))
    (j : Int) :
    cycSum (fun i=>sign i*e i) g j n =
      cycSum (fun i=>sign i*e i) g (j-1) n := by
  let Q := fun i=>sign i*P i
  let E := fun i=>sign i*e i
  have hQp : ∀ i, Q (i+(n:Int)*g)=Q i := by
    intro i
    dsimp [Q]
    rw [←hR,sign_even_shift i r hr,hP]
  have hback := sum_shift_back Q g j u n t hU hQp
  have hsigned : ∀ i, Q i-Q (i-u)=18*sign i+9*(E i-E (i-1)) := by
    intro i
    have hsu : sign (i-u) = -sign i := by
      have hmod : (-u)%2=1 := by omega
      simpa only [Int.sub_eq_add_neg] using sign_odd_shift i (-u) hmod
    have hs1 : sign (i-1) = -sign i := by
      simpa only [Int.sub_eq_add_neg] using sign_odd_shift i (-1) (by decide)
    dsimp only [Q,E]
    rw [hsu,hs1]
    have h := hEq i
    by_cases hi : i%2=0
    · have hsign : sign i=1 := by simp [sign,hi]
      rw [hsign]
      omega
    · have hsign : sign i = -1 := by simp [sign,hi]
      rw [hsign]
      omega
  have hsignsum : cycSum sign g j n=0 := by
    rw [hn]
    exact sum_sign_zero g j hg k
  have hsum := sum_congr
    (fun i=>Q i-Q (i-u)) (fun i=>18*sign i+9*(E i-E (i-1)))
    g j n hsigned
  simp only [sum_sub,sum_add,sum_scale,sum_translate_sub] at hsum
  rw [hback,hsignsum] at hsum
  change cycSum E g j n=cycSum E g (j-1) n
  omega

/-- Sum the unsigned cycle counts over the first c residue classes. -/
def residueCount (e : Int→Int) (g : Int) (n : Nat) : Nat → Int
  | 0=>0
  | c+1=>residueCount e g n c+cycSum e g (c:Int) n

private theorem count_uniform (e : Int→Int) (g : Int) (n c : Nat)
    (h : ∀ j:Int, cycSum e g j n=cycSum e g (j-1) n) :
    residueCount e g n c=(c:Int)*cycSum e g 0 n := by
  have he : ∀ j:Nat, cycSum e g (j:Int) n=cycSum e g 0 n := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        have hz := h ((j+1:Nat):Int)
        rw [show ((j+1:Nat):Int)-1=(j:Int) by omega] at hz
        exact hz.trans ih
  induction c with
  | zero=>simp [residueCount]
  | succ c ih =>
      simp only [residueCount,ih,he]
      have hc : ((c+1:Nat):Int)=(c:Int)+1 := by omega
      rw [hc,Int.add_mul,Int.one_mul]

/-- For a Run24-shaped odd-spike mask the total is 2(k+1), and the new
minus stride is 14+8k. Any odd common divisor of the old positive stride
and new minus stride must be 1 or 3. Width/physical compatibility and the
particular mask total are explicit hypotheses. -/
theorem run24_common_divisor
    (P e : Int→Int) (g n t v k : Nat) (r u : Int)
    (hgp : 0<g) (hg : g%2=1) (hr : r%2=0) (hu : u%2=1)
    (hR : r=(n:Int)*(g:Int)) (hU : u=(t:Int)*(g:Int))
    (hn : n=2*v) (hrank : r=14+8*(k:Int))
    (hP : ∀ j, P (j+r)=P j) (he : ∀ j, e (j+r)=e j)
    (hEq : ∀ j, P j+P (j-u)=18+9*(e j+e (j-1)))
    (hOdd : ∀ j, j%2=0 → e j=0)
    (hCount : residueCount e (g:Int) n g=2*((k:Int)+1)) :
    g=1 ∨ g=3 := by
  have hneg : ∀ i, sign i*e i=(-1)*e i := by
    intro i
    by_cases hi : i%2=0
    · simp [sign,hi,hOdd i hi]
    · simp [sign,hi]
  have hcounts : ∀ j:Int, cycSum e (g:Int) j n=cycSum e (g:Int) (j-1) n := by
    intro j
    have hc := charge_neighbour_equal P e (g:Int) r u n t v
      (by omega) hr hu hR hU hn hP he hEq j
    have h1 := sum_congr (fun i=>sign i*e i) (fun i=>(-1)*e i) (g:Int) j n hneg
    have h2 := sum_congr (fun i=>sign i*e i) (fun i=>(-1)*e i) (g:Int) (j-1) n hneg
    rw [h1,h2,sum_scale,sum_scale] at hc
    omega
  have htotal := count_uniform e (g:Int) n g hcounts
  rw [hCount] at htotal
  let C := cycSum e (g:Int) 0 n
  have hc : (g:Int)*C=2*((k:Int)+1) := htotal.symm
  have hnr : (g:Int)*(n:Int)=14+8*(k:Int) := by
    rw [Int.mul_comm,←hR,hrank]
  let a := (n:Int)-4*C
  have h6 : (g:Int)*a=6 := by
    dsimp [a]
    rw [Int.mul_sub,show (g:Int)*(4*C)=4*((g:Int)*C) by
      rw [←Int.mul_assoc,Int.mul_comm (g:Int) 4,Int.mul_assoc],hnr,hc]
    omega
  have ha : 1≤a := by
    by_cases h : 1≤a
    · exact h
    · have hx := Int.mul_le_mul_of_nonneg_left (show a≤0 by omega) (show 0≤(g:Int) by omega)
      rw [Int.mul_zero,h6] at hx
      omega
  have hle := Int.mul_le_mul_of_nonneg_left ha (show 0≤(g:Int) by omega)
  rw [Int.mul_one,h6] at hle
  have h5 : g≠5 := by
    intro h
    rw [h] at h6
    omega
  omega

#print axioms charge_neighbour_equal
#print axioms run24_common_divisor
end Fusion196.ForwardStrideCharge
