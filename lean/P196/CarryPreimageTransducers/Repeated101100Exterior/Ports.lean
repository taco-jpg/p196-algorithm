import P196.CarryPreimageTransducers.Repeated101100Exterior.Clock

/-! The exact all-base source port quotient and its actual TStep bridge.
Nonoverflow partner digits are omitted by the source graph and stored as zero. -/
namespace P196.PaperRepeated101100Exterior

open MultiCounterJunction
open PaperRepeated101100

abbrev Port := PaperAdjacentOnes.Port

def canonicalPort (g : Bool) : Port := ⟨0,bit g,bit g⟩

def validPort (b : Nat) (g : Bool) (s : Port) : Prop :=
  s.low ≤ 1 ∧ s.high ≤ 1 ∧ s.digit < b ∧ (g=false → s.digit=0)

instance (b : Nat) (g : Bool) (s : Port) : Decidable (validPort b g s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def nextCoefficient (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) : Nat :=
  (x+s.low)%b + if g then s.digit else (x+bit c)%b

def outputPort (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) : Port :=
  ⟨(x+s.low)/b,bit c,if g then (x+bit c)%b else 0⟩

def LocalStep (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) : Prop :=
  x ≤ 2*b-2 ∧ y ≤ 2*b-2 ∧ (x+bit c)/b=s.high ∧ y=nextCoefficient b g s x c

instance (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) :
    Decidable (LocalStep b g s x c y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def SourceStep (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) : Prop :=
  LocalStep b g s x c y ∧ o=outputPort b g s x c

instance (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) (y : Nat) (o : Port) :
    Decidable (SourceStep b g s x c y o) := inferInstanceAs (Decidable (_ ∧ _))

def quotientPort (g : Bool) (s : TState) : Port := ⟨s.a,s.h,if g then s.z else 0⟩

/-- Projection from the existing transducer preserves the actual outgoing
high carry and erases only the partner digit unused at nonoverflow times. -/
theorem source_step_of_tstep {b x y : Nat} {g : Bool} {s o : TState}
    (hx : x ≤ 2*b-2) (hy : y ≤ 2*b-2) (h : TStep b (bit g) x y s o) :
    ∃ c : Bool, SourceStep b g (quotientPort g s) x c y (quotientPort g o) ∧ o.h=bit c := by
  obtain ⟨c,hc,hd,he,ho⟩ := h
  have hc' : c=0 ∨ c=1 := by omega
  rcases hc' with rfl | rfl
  · refine ⟨false,⟨⟨hx,hy,hd,?_⟩,?_⟩,?_⟩
    · cases g <;> simpa [nextCoefficient,quotientPort,bit] using he
    · subst o; cases g <;> rfl
    · subst o; rfl
  · refine ⟨true,⟨⟨hx,hy,hd,?_⟩,?_⟩,?_⟩
    · cases g <;> simpa [nextCoefficient,quotientPort,bit] using he
    · subst o; cases g <;> rfl
    · subst o; rfl

theorem root_local_iff (b : Nat) (g : Bool) (x : Nat) (c : Bool) (y : Nat) :
    LocalStep b g (canonicalPort g) x c y ↔ CarryStep b g x c y := by
  rw [carry_step_iff]
  cases g <;> simp [LocalStep,canonicalPort,nextCoefficient,next,bit]

theorem canonical_valid (b : Nat) (hb : 2 ≤ b) (g : Bool) : validPort b g (canonicalPort g) := by
  cases g <;> simp [validPort,canonicalPort,bit] <;> omega

theorem output_valid {b : Nat} (hb : 2 ≤ b) {g : Bool} {s o : Port} {x y : Nat} {c : Bool}
    (hv : validPort b g s) (h : SourceStep b g s x c y o) : validPort b g o := by
  rw [h.2]
  have hx := h.1.1
  have hc := bit_le c
  have hl := hv.1
  unfold validPort outputPort
  refine ⟨?_,hc,?_,?_⟩
  · change (x+s.low)/b ≤ 1
    have hd : (x+s.low)/b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · cases g with
    | false => change 0 < b; omega
    | true => exact Nat.mod_lt _ (by omega)
  · intro hg
    subst g
    rfl

/-- A local source step lifts after restoring the single unused digit. -/
theorem source_step_lift_exact {b x y : Nat} {g : Bool} {s o : Port} {c : Bool}
    (h : SourceStep b g s x c y o) (z : Nat) (hz : g=true → z=s.digit) (e : Bool) :
    TStep b (bit g) x y ⟨s.low,s.high,z,e⟩
      ⟨o.low,o.high,(x+bit c)%b,
        e || decide ((x+s.low)%b ≠ if g then z else (x+bit c)%b)⟩ := by
  obtain ⟨⟨_,_,hd,he⟩,ho⟩ := h
  subst o
  refine ⟨bit c,bit_le c,hd,?_,?_⟩
  · cases hg : g
    · simpa [nextCoefficient,bit,hg] using he
    · simpa [nextCoefficient,bit,hg, hz hg] using he
  · cases g <;> rfl

end P196.PaperRepeated101100Exterior
