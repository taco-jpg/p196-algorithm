import Std
set_option autoImplicit false
namespace ForwardSkewFlux

inductive Clock where
  | flat
  | grow

/-- Integral signatures of an isolated physical interior packet.
The adapter from directed carry differences is the accompanying paper's
one-index reindexing identity. The carry sums here are unrestricted integers. -/
def massStep (m u v : Int) : Int := 2*m-9*(u+v)

def altStep (g : Clock) (a u v : Int) : Int :=
  match g with
  | .flat => 2*a-11*(u+v)
  | .grow => 11*(v-u)

theorem mass_mod9 (m u v : Int) :
    massStep m u v % 9 = (2*m)%9 := by
  unfold massStep
  omega

theorem mass_congruence (m n u v u' v' : Int)
    (h : m%9=n%9) :
    massStep m u v % 9 = massStep n u' v' % 9 := by
  unfold massStep
  omega

theorem growth_zero_alt (a u v : Int) :
    altStep .grow a u v % 11 = 0 := by
  unfold altStep
  omega

theorem alt_preserves_zero (g : Clock) (a u v : Int)
    (h : a%11=0) : altStep g a u v % 11 = 0 := by
  cases g <;> unfold altStep <;> omega

structure Charge where
  clock : Clock
  u : Int
  v : Int

def runAlt : List Charge → Int → Int
  | [], a => a
  | c::cs, a => runAlt cs (altStep c.clock a c.u c.v)

theorem run_preserves_zero (cs : List Charge) (a : Int)
    (h : a%11=0) : runAlt cs a % 11=0 := by
  induction cs generalizing a with
  | nil => exact h
  | cons c cs ih =>
    exact ih _ (alt_preserves_zero c.clock a c.u c.v h)

/-- Arbitrary subsequent nonlinear internal carry histories cannot recover
an isolated translated unit, regardless of its sign. -/
theorem no_unit_after_growth (cs : List Charge) (a u v : Int) :
    runAlt cs (altStep .grow a u v) ≠ 1 ∧
    runAlt cs (altStep .grow a u v) ≠ -1 := by
  have h := run_preserves_zero cs (altStep .grow a u v)
    (growth_zero_alt a u v)
  constructor <;> intro he <;> omega

/-- Boundary terms at a finite interior window. The two signs encode
the parity of its left and right physical indices. -/
def growFlux (s t al ar bl br cl cr : Int) : Int :=
  s*(al+bl-10*cl)+t*(ar+br-10*cr)

theorem grow_flux_mod11 (s t al ar bl br cl cr : Int) :
    growFlux s t al ar bl br cl cr % 11 =
      (s*(al+bl+cl)+t*(ar+br+cr))%11 := by
  unfold growFlux
  simp only [Int.mul_sub, Int.mul_add]
  have h1 : s*(10*cl)=10*(s*cl) := by rw [Int.mul_left_comm]
  have h2 : t*(10*cr)=10*(t*cr) := by rw [Int.mul_left_comm]
  rw [h1,h2]
  omega

theorem growth_boundary_required (a u v flux : Int)
    (h : (altStep .grow a u v + flux)%11 ≠ 0) :
    flux%11 ≠ 0 := by
  unfold altStep at h
  omega

theorem cycle_residues :
    (List.range 6).map (fun n => (2^n : Nat)%9) =
      [1,2,4,8,7,5] := by decide

theorem eight_not_signed_return :
    ((4*2^8 : Int)%9 ≠ 4) ∧ ((4*2^8 : Int)%9 ≠ (-4)%9) := by
  decide

#print axioms mass_mod9
#print axioms mass_congruence
#print axioms growth_zero_alt
#print axioms alt_preserves_zero
#print axioms run_preserves_zero
#print axioms no_unit_after_growth
#print axioms grow_flux_mod11
#print axioms growth_boundary_required
#print axioms cycle_residues
#print axioms eight_not_signed_return
end ForwardSkewFlux
