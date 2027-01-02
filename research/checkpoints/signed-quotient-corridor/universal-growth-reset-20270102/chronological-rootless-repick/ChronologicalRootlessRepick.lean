import Std
namespace ChronologicalRootlessRepick
set_option autoImplicit false
set_option warningAsError true

abbrev Pair := Int × Int
abbrev Port := Int × Int
def bit (a : Int) : Prop := 0 ≤ a ∧ a ≤ 1
def digit (a : Int) : Prop := 0 ≤ a ∧ a ≤ 9
def legal (u : Port) : Prop := bit u.1 ∧ bit u.2

/-- Exterior cut u, inner cut v, old raw q, actual output digits
    z=(low,high). The genuine F exterior starts (0,0). -/
def edge (u v : Port) (q : Int) (z : Pair) : Prop :=
  legal u ∧ legal v ∧ 0 ≤ q ∧ q ≤ 18 ∧
  digit z.1 ∧ digit z.2 ∧
  z.1 = q + u.1 - 10*v.1 ∧ z.2 = q + v.2 - 10*u.2

theorem flat_outer (v : Port) (q : Int) (z : Pair)
    (h : edge (0,0) v q z) :
    z.1 ≤ z.2 ∧ (z.1=z.2 → v=(0,0)) := by
  rcases v with ⟨l,r⟩
  rcases z with ⟨a,b⟩
  simp [edge,legal,bit,digit] at h
  constructor
  · omega
  · intro he
    change a=b at he
    congr <;> omega

/-- Outside-first lexicographic comparison, ignoring an optional equal true center. -/
def oriented : List Pair → Prop
  | [] => True
  | z::zs => z.1 < z.2 ∨ z.1 = z.2 ∧ oriented zs

inductive Path : Port → List Pair → Prop
  | nil (u : Port) : Path u []
  | cons {u v : Port} {q : Int} {z : Pair} {zs : List Pair} :
      edge u v q z → Path v zs → Path u (z::zs)

theorem flat_path_oriented {u : Port} {zs : List Pair}
    (h : Path u zs) : u=(0,0) → oriented zs := by
  induction h with
  | nil u => intro _; trivial
  | @cons u v q z zs hE hP ih =>
    intro hu
    subst u
    have h := flat_outer v q z hE
    simp only [oriented]
    by_cases he : z.1=z.2
    · exact Or.inr ⟨he, ih (h.2 he)⟩
    · exact Or.inl (by omega)

/-- Growth requires q≥9 because even a high-side incoming carry of one
    cannot overflow smaller q. -/
theorem growth_outer_raw (q h : Int) (hh : bit h) (hg : 10 ≤ q+h) :
    9 ≤ q := by
  unfold bit at hh
  omega

/-- Rootless-oriented endpoint repick for every nonsaturated growth head. -/
theorem endpoint_selector (q : Int) (hq : 9 ≤ q ∧ q ≤ 17) :
    ∃ a b : Int, 2 ≤ a ∧ a < b ∧ b ≤ 9 ∧ a+b=q := by
  by_cases h : q≤11
  · exact ⟨2,q-2,by omega,by omega,by omega,by omega⟩
  · exact ⟨q-9,9,by omega,by omega,by omega,by omega⟩

theorem saturated_pair (a b : Int) (ha : digit a) (hb : digit b)
    (h : a+b=18) : a=9 ∧ b=9 := by
  unfold digit at *
  omega

/-- One unequal mirrored pair can always be oriented to make the high
    side smaller, with the same raw coefficient. -/
theorem orient_unequal (a b : Int) (ha : digit a) (hb : digit b)
    (h : a≠b) :
    ∃ l r : Int, digit l ∧ digit r ∧ r<l ∧ l+r=a+b ∧
      ((l=a ∧ r=b) ∨ (l=b ∧ r=a)) := by
  by_cases hlt : a<b
  · exact ⟨b,a,hb,ha,hlt,by omega,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨a,b,ha,hb,by omega,rfl,Or.inl ⟨rfl,rfl⟩⟩

/-- In a reversal-invariant pair of histories with equal weight, one
    rootless member already accounts for half the pair mass. -/
def totalMass : List (Int × Int) → Int
  | [] => 0
  | p::ps => p.1+p.2+totalMass ps
def chosenMass : List (Int × Int) → Int
  | [] => 0
  | p::ps => p.1+chosenMass ps
theorem balanced_pairs (ps : List (Int × Int))
    (h : ∀ p ∈ ps, p.1=p.2) : totalMass ps = 2*chosenMass ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ t ∈ ps, t.1=t.2 := by
      intro t ht
      exact h t (by simp [ht])
    simp only [totalMass,chosenMass]
    have hi := ih ht
    omega

#print axioms flat_outer
#print axioms flat_path_oriented
#print axioms growth_outer_raw
#print axioms endpoint_selector
#print axioms saturated_pair
#print axioms orient_unequal
#print axioms balanced_pairs
end ChronologicalRootlessRepick
