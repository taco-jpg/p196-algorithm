import CompactSpatialTwelveRing
import CompactFiniteColumnCycle

/-! Exact full-field defect transport relative to the original twelve-time ring.
All actual columns and ports retain their full Time240 dependence. The local
certificate has signed linear equalities, both decimal digit ranges, and the
original source-port validity. It assumes neither a periodic actual defect
nor a canonical choice of either carry. -/
namespace Rec0Rotation.CompactSpatialDefectCertificate
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactFiniteColumnCycle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def delta (a b : Nat) : Int := (a : Int)-(b : Int)

def lowDigit (p q : Port) (x : Nat) : Int :=
  (x : Int)+(p.lo : Int)-10*(q.lo : Int)

def highDigit (p q : Port) (x : Nat) : Int :=
  (x : Int)+(q.hi : Int)-10*(p.hi : Int)

def PhaseLinear (t : Nat) (p q : Port) (x y : Nat) : Prop :=
  if t%4=0 then
    lowDigit p q x=(p.delay : Int) ∧
    (y : Int)=highDigit p q x+(q.delay : Int)
  else if t%2=0 then
    (y : Int)=lowDigit p q x+(p.delay : Int) ∧
    highDigit p q x=(q.delay : Int)
  else
    (y : Int)=lowDigit p q x+highDigit p q x ∧ q.delay=0

def LinearStep (t : Nat) (p q : Port) (x y : Nat) : Prop :=
  Valid t p ∧ x≤18 ∧ y≤18 ∧
  (0≤lowDigit p q x ∧ lowDigit p q x≤9) ∧
  (0≤highDigit p q x ∧ highDigit p q x≤9) ∧
  PhaseLinear t p q x y

def lowChange (p0 q0 p q : Port) (x0 x : Nat) : Int :=
  delta x x0+delta p.lo p0.lo-10*delta q.lo q0.lo

def highChange (p0 q0 p q : Port) (x0 x : Nat) : Int :=
  delta x x0+delta q.hi q0.hi-10*delta p.hi p0.hi

def PhaseDefect (t : Nat) (p0 q0 : Port) (x0 y0 : Nat)
    (p q : Port) (x y : Nat) : Prop :=
  if t%4=0 then
    lowChange p0 q0 p q x0 x=delta p.delay p0.delay ∧
    delta y y0=highChange p0 q0 p q x0 x+delta q.delay q0.delay
  else if t%2=0 then
    delta y y0=lowChange p0 q0 p q x0 x+delta p.delay p0.delay ∧
    highChange p0 q0 p q x0 x=delta q.delay q0.delay
  else
    delta y y0=lowChange p0 q0 p q x0 x+highChange p0 q0 p q x0 x ∧
    delta q.delay q0.delay=0

def DefectStep (t : Nat) (p0 q0 : Port) (x0 y0 : Nat)
    (p q : Port) (x y : Nat) : Prop :=
  Valid t p ∧ x≤18 ∧ y≤18 ∧
  (0≤lowDigit p0 q0 x0+lowChange p0 q0 p q x0 x ∧
    lowDigit p0 q0 x0+lowChange p0 q0 p q x0 x≤9) ∧
  (0≤highDigit p0 q0 x0+highChange p0 q0 p q x0 x ∧
    highDigit p0 q0 x0+highChange p0 q0 p q x0 x≤9) ∧
  PhaseDefect t p0 q0 x0 y0 p q x y

private theorem low_quotient (p q : Port) (x : Nat) :
    (x+p.lo)/10=q.lo ↔
      0≤lowDigit p q x ∧ lowDigit p q x≤9 := by
  unfold lowDigit
  omega

private theorem high_quotient (p q : Port) (x : Nat) :
    (x+q.hi)/10=p.hi ↔
      0≤highDigit p q x ∧ highDigit p q x≤9 := by
  unfold highDigit
  omega

private theorem phase_pair (t : Nat) (p q : Port) (x y : Nat)
    (hl : (x+p.lo)/10=q.lo) (hh : (x+q.hi)/10=p.hi) :
    (Emit t p.delay ((x+p.lo)%10) ((x+q.hi)%10) y ∧
      W20Spatial.Bind t ((x+q.hi)%10) y q.delay) ↔
    PhaseLinear t p q x y := by
  have hlow : lowDigit p q x=((x+p.lo)%10 : Int) := by
    unfold lowDigit
    omega
  have hhigh : highDigit p q x=((x+q.hi)%10 : Int) := by
    unfold highDigit
    omega
  have h10 : ¬ (1 : Nat)=0 := by decide
  have h01 : ¬ (0 : Nat)=1 := by decide
  by_cases h4 : t%4=0
  · have h2 : t%2=0 := by omega
    simp only [Emit,W20Spatial.Bind,clock,advance,PhaseLinear,
      h4,h2,h10,h01,↓reduceIte,Nat.add_zero,hlow,hhigh]
    constructor <;> rintro ⟨he,hb⟩ <;> constructor <;> omega
  · by_cases h2 : t%2=0
    · simp only [Emit,W20Spatial.Bind,clock,advance,PhaseLinear,
        h4,h2,h10,h01,↓reduceIte,hlow,hhigh]
      constructor <;> rintro ⟨he,hb⟩ <;> constructor <;> omega
    · simp only [Emit,W20Spatial.Bind,clock,advance,PhaseLinear,
        h4,h2,h10,h01,↓reduceIte,hlow,hhigh]
      constructor <;> rintro ⟨he,hb⟩ <;> constructor <;> omega

private theorem step_linear_iff (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ LinearStep t p q x y := by
  constructor
  · rintro ⟨hp,hx,hy,hl,hh,he,hb⟩
    exact ⟨hp,hx,hy,(low_quotient p q x).mp hl,
      (high_quotient p q x).mp hh,(phase_pair t p q x y hl hh).mp ⟨he,hb⟩⟩
  · rintro ⟨hp,hx,hy,hl,hh,hphase⟩
    have hlow := (low_quotient p q x).mpr hl
    have hhigh := (high_quotient p q x).mpr hh
    have hpair := (phase_pair t p q x y hlow hhigh).mpr hphase
    exact ⟨hp,hx,hy,hlow,hhigh,hpair.1,hpair.2⟩

private theorem low_recompose (p0 q0 p q : Port) (x0 x : Nat) :
    lowDigit p0 q0 x0+lowChange p0 q0 p q x0 x=lowDigit p q x := by
  unfold lowDigit lowChange delta
  omega

private theorem high_recompose (p0 q0 p q : Port) (x0 x : Nat) :
    highDigit p0 q0 x0+highChange p0 q0 p q x0 x=highDigit p q x := by
  unfold highDigit highChange delta
  omega

private theorem phase_difference (t : Nat) (p0 q0 : Port) (x0 y0 : Nat)
    (p q : Port) (x y : Nat) (h0 : PhaseLinear t p0 q0 x0 y0) :
    PhaseLinear t p q x y ↔ PhaseDefect t p0 q0 x0 y0 p q x y := by
  by_cases h4 : t%4=0
  · simp only [PhaseLinear,PhaseDefect,h4,↓reduceIte] at h0 ⊢
    rcases h0 with ⟨ha,hb⟩
    simp only [lowChange,highChange,delta,lowDigit,highDigit] at *
    constructor <;> rintro ⟨hc,hd⟩ <;> constructor <;> omega
  · by_cases h2 : t%2=0
    · simp only [PhaseLinear,PhaseDefect,h4,h2,↓reduceIte] at h0 ⊢
      rcases h0 with ⟨ha,hb⟩
      simp only [lowChange,highChange,delta,lowDigit,highDigit] at *
      constructor <;> rintro ⟨hc,hd⟩ <;> constructor <;> omega
    · simp only [PhaseLinear,PhaseDefect,h4,h2,↓reduceIte] at h0 ⊢
      rcases h0 with ⟨ha,hb⟩
      simp only [lowChange,highChange,delta,lowDigit,highDigit] at *
      constructor <;> rintro ⟨hc,hd⟩ <;> constructor <;> omega

/-- Exact original Step equivalence. Target validity is not an extra premise. -/
theorem step_defect_iff (t : Nat) (p0 q0 : Port) (x0 y0 : Nat)
    (p q : Port) (x y : Nat) (h0 : Step t p0 x0 y0 q0) :
    Step t p x y q ↔ DefectStep t p0 q0 x0 y0 p q x y := by
  have hb := (step_linear_iff t p0 q0 x0 y0).mp h0
  rcases hb with ⟨_,_,_,_,_,hp⟩
  have he := phase_difference t p0 q0 x0 y0 p q x y hp
  rw [step_linear_iff]
  simp only [LinearStep,DefectStep,low_recompose,high_recompose,he]

/-- Interior-to-exterior reference cuts follow the accepted spatial ring backwards. -/
def referenceSite (k : Nat) : Site4 := ⟨(4-k%4)%4,by omega⟩

def referenceProfile (k : Nat) : Profile := ringProfile (referenceSite k)

def referenceColumn (k : Nat) : Column := ringColumn (referenceSite (k+1))

private theorem reference_next (k : Nat) :
    nextSite (referenceSite (k+1))=referenceSite k := by
  apply Fin.ext
  dsimp only [nextSite,referenceSite]
  omega

private theorem reference_link (k : Nat) :
    Link (referenceProfile (k+1)) (referenceColumn k) (referenceProfile k) := by
  have h := ring_links (referenceSite (k+1))
  simpa only [referenceProfile,referenceColumn,reference_next] using h

private theorem ring_defect_link_iff (k : Nat) (p q : Profile) (x : Column) :
    Link p x q ↔
    ∀ i : Time, DefectStep i.val
      (referenceProfile (k+1) i) (referenceProfile k i)
      (referenceColumn k i) (referenceColumn k (tick i))
      (p i) (q i) (x i) (x (tick i)) := by
  constructor
  · intro h i
    exact (step_defect_iff i.val _ _ _ _ _ _ _ _ (reference_link k i)).mp (h i)
  · intro h i
    exact (step_defect_iff i.val _ _ _ _ _ _ _ _ (reference_link k i)).mpr (h i)

def terminalProfile (E : Time → Fin 2) : Profile :=
  fun i => Rec0Rotation.CompactSpatialTwelvePorts.portFamily i.val (E i)

/-- The only inspected indices are 0..r for profiles and 0..r-1 for columns.
The terminal port family is unrestricted over all240 times. -/
def DefectCap (u r : Nat) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) : Prop :=
  P 0=terminalProfile E ∧ P r=(fun i : Time => donorPort u i.val) ∧
  ∀ k : Nat, k<r → ∀ i : Time,
    DefectStep i.val
      (referenceProfile (k+1) i) (referenceProfile k i)
      (referenceColumn k i) (referenceColumn k (tick i))
      (P (k+1) i) (P k i) (X k i) (X k (tick i))

/-- The actual coefficient list is exterior first; temporal order is unchanged. -/
def outwardColumns (X : Nat → Column) : Nat → List Column
  | 0 => []
  | r+1 => X r :: outwardColumns X r

private theorem outward_length (X : Nat → Column) (r : Nat) :
    (outwardColumns X r).length=r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [outwardColumns,List.length_cons,ih]

private theorem outward_congr (X Y : Nat → Column) :
    ∀ r : Nat, (∀ k : Nat, k<r → X k=Y k) →
      outwardColumns X r=outwardColumns Y r := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    exact (congrArg (fun c => c :: outwardColumns X r) (h r (by omega))).trans
      (congrArg (List.cons (Y r)) (ih (fun k hk => h k (by omega))))

private theorem indexed_join (P : Nat → Profile) (X : Nat → Column) :
    ∀ r : Nat,
      (∀ k : Nat, k<r → Link (P (k+1)) (X k) (P k)) →
      Joined (outwardColumns X r) (P r) (P 0) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro h
    exact ⟨P r,h r (by omega),ih (fun k hk => h k (by omega))⟩

private theorem indexed_recover :
    ∀ (xs : List Column) (p q : Profile), Joined xs p q →
      ∃ (P : Nat → Profile) (X : Nat → Column),
        P 0=q ∧ P xs.length=p ∧
        (∀ k : Nat, k<xs.length → Link (P (k+1)) (X k) (P k)) ∧
        outwardColumns X xs.length=xs := by
  intro xs
  induction xs with
  | nil =>
    intro p q h
    change p=q at h
    refine ⟨fun _ => q,fun _ _ => 0,rfl,h.symm,?_,rfl⟩
    intro k hk
    simp only [List.length_nil] at hk
    omega
  | cons x xs ih =>
    intro p q h
    rcases h with ⟨m,hx,ht⟩
    rcases ih m q ht with ⟨P,X,h0,hr,hs,hcols⟩
    let P' : Nat → Profile := fun k => if k=xs.length+1 then p else P k
    let X' : Nat → Column := fun k => if k=xs.length then x else X k
    have hp (k : Nat) (hk : k≤xs.length) : P' k=P k := by
      simp only [P',show k≠xs.length+1 by omega,ite_false]
    have hc (k : Nat) (hk : k<xs.length) : X' k=X k := by
      simp only [X',show k≠xs.length by omega,ite_false]
    have hpEnd : P' (xs.length+1)=p := by simp [P']
    have hxEnd : X' xs.length=x := by simp [X']
    refine ⟨P',X',(hp 0 (by omega)).trans h0,?_,?_,?_⟩
    · simpa only [List.length_cons] using hpEnd
    · intro k hk
      have hkl : k<xs.length+1 := by simpa only [List.length_cons] using hk
      by_cases he : k=xs.length
      · subst k
        rw [hpEnd,hxEnd,hp xs.length (Nat.le_refl _),hr]
        exact hx
      · have hklt : k<xs.length := by omega
        simpa only [hp (k+1) (by omega),hp k (by omega),hc k hklt]
          using hs k hklt
    · have heq : outwardColumns X' xs.length=outwardColumns X xs.length :=
        outward_congr X' X xs.length hc
      change X' xs.length :: outwardColumns X' xs.length=x::xs
      rw [hxEnd,heq,hcols]

private theorem defect_chain (u r : Nat) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) (h : DefectCap u r E P X) :
    Joined (outwardColumns X r) (fun i : Time => donorPort u i.val)
      (terminalProfile E) := by
  have hs (k : Nat) (hk : k<r) : Link (P (k+1)) (X k) (P k) :=
    (ring_defect_link_iff k (P (k+1)) (P k) (X k)).mpr (h.2.2 k hk)
  have hj := indexed_join P X r hs
  simpa only [h.1,h.2.1] using hj

/-- Exact completeness for the SAME finite columns, including the zero-depth case.
The right side contains only finite signed arithmetic and full boundary equality. -/
theorem defect_cap_iff (u : Nat) (E : Time → Fin 2) (xs : List Column) :
    Joined xs (fun i : Time => donorPort u i.val) (terminalProfile E) ↔
    ∃ (P : Nat → Profile) (X : Nat → Column),
      DefectCap u xs.length E P X ∧ outwardColumns X xs.length=xs := by
  constructor
  · intro h
    rcases indexed_recover xs (fun i : Time => donorPort u i.val)
      (terminalProfile E) h with ⟨P,X,h0,hr,hs,hcols⟩
    refine ⟨P,X,⟨h0,hr,?_⟩,hcols⟩
    intro k hk
    exact (ring_defect_link_iff k (P (k+1)) (P k) (X k)).mp (hs k hk)
  · rintro ⟨P,X,h,hcols⟩
    simpa only [hcols] using defect_chain u xs.length E P X h

/-- A finite defect solution produces the original three-lap checker directly. -/
theorem defect_cap_cycle (u r : Nat) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) (h : DefectCap u r E P X) :
    Rec0Rotation.CompactArbitraryCycle.compactCycleCheck u 3
      (sampleLaps (assembledRows (outwardColumns X r)))=true :=
  finite_cap_cycle u E (outwardColumns X r) (defect_chain u r E P X h)

/-- The exact constructed coefficients supply the original positive seed. -/
theorem defect_cap_seed (u r : Nat) (hu : u≤19) (E : Time → Fin 2)
    (P : Nat → Profile) (X : Nat → Column) (h : DefectCap u r E P X)
    (q : Nat) (hq : 240≤q) :
    0<val 10 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (outwardColumns X r) (0 : Time)))) ∧
    Lychrel 10 (val 10
      (template 0 q
        (replaceCore u periodicDonor
          (assembledRows (outwardColumns X r) (0 : Time))))) ∧
    wordIter 240 (template 0 q
      (replaceCore u periodicDonor
        (assembledRows (outwardColumns X r) (0 : Time)))) =
      template 0 (q+3)
        (replaceCore u periodicDonor
          (assembledRows (outwardColumns X r) (0 : Time))) :=
  finite_cap_seed u hu E (outwardColumns X r) (defect_chain u r E P X h) q hq

#print axioms step_defect_iff
#print axioms defect_cap_iff
#print axioms defect_cap_cycle
#print axioms defect_cap_seed
end Rec0Rotation.CompactSpatialDefectCertificate
