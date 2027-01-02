import P196.Foundations.LychrelDigitSums

/-! Source-only: exact finite-interval carry flux and the fixed-port
Run27 perturbation obstruction. The physical cells use the repository's
actual width-dependent nextColumns, not a new recurrence. -/
namespace Run27StockFlux
open DecimalDigits FoldedDecimal

def lo (q : Nat → Nat) (i : Nat) : Int := carry q (i+1)
def hi (q : Nat → Nat) (L i : Nat) : Int := carry q (L-i)

def fluxF (q : Nat → Nat) (L i : Nat) : Int :=
  lo q i - hi q L (i+1)

def fluxG (q : Nat → Nat) (L i : Nat) : Int :=
  (q i : Int) + lo q i - hi q L i

theorem physical_F_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hp : 0 < i) (hiL : i < L)
    (hf : carry q L = 0) :
    (nextColumns q L i : Int) - 2*(q i : Int) +
      9*(lo q i + hi q L i) =
      fluxF q L (i-1) - fluxF q L i := by
  have h := next_column_no_overflow q L i hiL ha.2.2.2.1 hf
  have he1 : i-1+1=i := by omega
  have he2 : L-(i+1)=L-1-i := by omega
  simp only [fluxF,lo,hi,he1,he2]
  omega

theorem physical_G_cell (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hp : 0 < i) (hiL : i < L)
    (hg : carry q L = 1) :
    (nextColumns q L i : Int) - 2*(q i : Int) +
      9*(lo q i + hi q L (i-1)) =
      fluxG q L (i-1) - fluxG q L i := by
  have h := next_column_overflow_interior q L i hp hiL ha.2.2.2.1 hg
  have he1 : i-1+1=i := by omega
  have he2 : L-(i-1)=L-i+1 := by omega
  simp only [fluxG,lo,hi,he1,he2]
  omega

def intervalSum (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n+1 => intervalSum f a n + f (a+n)

/-- Exact stock balance across both boundary currents, any interval size. -/
theorem interval_flux (q r mass J : Nat → Int) (a n : Nat)
    (ha : 0 < a)
    (hc : ∀ i, a ≤ i → i < a+n →
      r i - 2*q i + 9*mass i = J (i-1)-J i) :
    intervalSum r a n - 2*intervalSum q a n + 9*intervalSum mass a n =
      J (a-1)-J (a+n-1) := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    have hprev := ih (fun i hi hb => hc i hi (by omega))
    have hcur := hc (a+n) (by omega) (by omega)
    have he : a+(n+1)-1=a+n := by omega
    simp only [intervalSum,he]
    omega

theorem physical_F_flux (q : Nat → Nat) (L a n : Nat)
    (ha : Admissible L q) (hp : 0 < a) (hb : a+n ≤ L)
    (hf : carry q L=0) :
    intervalSum (fun i => (nextColumns q L i : Int)) a n -
      2*intervalSum (fun i => (q i : Int)) a n +
      9*intervalSum (fun i => lo q i + hi q L i) a n =
      fluxF q L (a-1)-fluxF q L (a+n-1) :=
  interval_flux (fun i => (q i : Int)) (fun i => (nextColumns q L i : Int))
    (fun i => lo q i + hi q L i) (fluxF q L) a n hp
    (fun i h1 h2 => physical_F_cell q L i ha (by omega) (by omega) hf)

theorem physical_G_flux (q : Nat → Nat) (L a n : Nat)
    (ha : Admissible L q) (hp : 0 < a) (hb : a+n ≤ L)
    (hg : carry q L=1) :
    intervalSum (fun i => (nextColumns q L i : Int)) a n -
      2*intervalSum (fun i => (q i : Int)) a n +
      9*intervalSum (fun i => lo q i + hi q L (i-1)) a n =
      fluxG q L (a-1)-fluxG q L (a+n-1) :=
  interval_flux (fun i => (q i : Int)) (fun i => (nextColumns q L i : Int))
    (fun i => lo q i + hi q L (i-1)) (fluxG q L) a n hp
    (fun i h1 h2 => physical_G_cell q L i ha (by omega) (by omega) hg)

theorem closed_flux_mod9 (S R M JL JR : Int)
    (h : R-2*S+9*M=JL-JR) (hclose : JL=JR) :
    R%9=(2*S)%9 := by omega

/-- The alternating paired-total decoration cancels at a G. The surviving
overlap residue is a discrete gradient of the high stock plus carry skew. -/
theorem overlap_G_gradient_mod9
    (a0 a1 a2 lam e0 e1 q0 q1 r c0 c1 b0 b1 : Int)
    (h0 : q0=9+9*e0+lam+a0-a1)
    (h1 : q1=9+9*e1-lam+a1-a2)
    (hg : r=q0+q1+c0+b1-10*(c1+b0)) :
    r%9=((a0+a1+c0-b0)-(a1+a2+c1-b1))%9 := by
  omega

/-- With all G carry bits fixed, perturbations of the reflected-low and
overlap raw states are forced by the high-state perturbation. -/
theorem perturbation_transfer (h0 h1 h2 da0 da1 db1 o0 o1 : Int)
    (ha0 : da0=h0+h1) (ha1 : da1=h1+h2)
    (hb1 : db1 = -da1)
    (ho0 : o0=h0-h1) (ho1 : o0+o1=da0+db1) :
    o1=h1-h2 := by omega

/-- The original U-cycle with its carry bits held fixed has no
nontrivial integer amplitude deformation, including across seams.
The inequalities are exactly the p-range and fixed B4 carry tests. -/
theorem fixed_cycle_perturbation_zero (d1 d2 d3 d4 : Int)
    (hHi1 : 0 ≤ d1) (hLo1 : 0 ≤ -d1)
    (hLo2 : 9 ≤ 9-d2)
    (hHi3 : 0 ≤ d3) (hO3 : 9 ≤ 9+d2-d3)
    (hLo4 : 18-d4 ≤ 18) (hB4 : 10 ≤ 10-d4) :
    d1=0 ∧ d2=0 ∧ d3=0 ∧ d4=0 := by omega

theorem safe_horizon_budget (k t g f : Nat)
    (ht : t=f+g) (hpot : t≤4*g+1) (horizon : 7*t+1<16*k) :
    t+f<4*k := by omega

theorem rank_budget_with_head_slack (k d t f : Nat)
    (ht : t=f+24*d) (hpot : t+2≤96*d) (hcontact : 4*k≤t+f) :
    k+1≤42*d := by omega

#print axioms physical_F_cell
#print axioms physical_G_cell
#print axioms interval_flux
#print axioms physical_F_flux
#print axioms physical_G_flux
#print axioms closed_flux_mod9
#print axioms overlap_G_gradient_mod9
#print axioms perturbation_transfer
#print axioms fixed_cycle_perturbation_zero
#print axioms safe_horizon_budget
#print axioms rank_budget_with_head_slack

end Run27StockFlux
