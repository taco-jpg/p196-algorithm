import P196.Actual196NongrowthAdjacency.Incoming1000CoreThree
import P196.Actual196NongrowthAdjacency.FullWordPath

/-!
The complementary original odd width has one even original center and two
post-growth core columns. Both edges retain the SAME physical midpoint,
which is fixed by reflection in each carry layer. The original predecessor
classes and center evenness are used inside the finite check.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo
open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open IncomingNineParity Incoming1000NineBoundary
open Incoming1000CoreThree (reflectState profileState_reflected)
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def coreValue (p x : Nat) : Nat := emission p x (p/10)

def coreSymbol (p x : Nat) : Symbol :=
  ⟨coreValue p x, by
    have h0 := Nat.mod_lt (x+p/10) (by decide : 0 < 10)
    have h1 := Nat.mod_lt (p+(x+p/10)/10) (by decide : 0 < 10)
    unfold coreValue emission
    omega⟩

def CoreAlternative (p x : Nat) (r : ProductState) : Prop :=
  EightClass p ∧ r = 15 ∧
    ((x = 8 ∧ coreValue p x = 16) ∨
      (x = 16 ∧ coreValue p x = 15))

private theorem finite_one : ∀ x : Symbol, ∀ r : ProductState,
    x.val%2 = 0 → reflectState r = r →
    edgeB (coreSymbol 1 x.val) 5 r = true →
    edgeB (coreSymbol 1 x.val) r 10 = true → False := by decide
private theorem finite_ten : ∀ x : Symbol, ∀ r : ProductState,
    x.val%2 = 0 → reflectState r = r →
    edgeB (coreSymbol 10 x.val) 5 r = true →
    edgeB (coreSymbol 10 x.val) r 10 = true → False := by decide
private theorem finite_eight : ∀ x : Symbol, ∀ r : ProductState,
    x.val%2 = 0 → reflectState r = r →
    edgeB (coreSymbol 8 x.val) 5 r = true →
    edgeB (coreSymbol 8 x.val) r 10 = true →
    (x.val = 8 ∨ x.val = 16) ∧ r = 15 := by decide
private theorem finite_seventeen : ∀ x : Symbol, ∀ r : ProductState,
    x.val%2 = 0 → reflectState r = r →
    edgeB (coreSymbol 17 x.val) 5 r = true →
    edgeB (coreSymbol 17 x.val) r 10 = true →
    (x.val = 8 ∨ x.val = 16) ∧ r = 15 := by decide

/-- Exact finite necessary classification with the original even center.
The apparent core17 alternative fails this same-midpoint test already. -/
theorem core_two_finite (p x : Nat) (r : ProductState)
    (hp : OneClass p ∨ EightClass p) (hx : x < 19) (he : x%2 = 0)
    (hr : reflectState r = r)
    (hl : edgeB (coreSymbol p x) 5 r = true)
    (hu : edgeB (coreSymbol p x) r 10 = true) : CoreAlternative p x r := by
  rcases hp with (rfl | rfl) | (rfl | rfl)
  · exact False.elim (finite_one ⟨x,hx⟩ r he hr hl hu)
  · exact False.elim (finite_ten ⟨x,hx⟩ r he hr hl hu)
  · obtain ⟨h, hr⟩ := finite_eight ⟨x,hx⟩ r he hr hl hu
    subst r
    rcases h with rfl | rfl <;>
      simp only [CoreAlternative, EightClass, coreValue, emission] <;> decide
  · obtain ⟨h, hr⟩ := finite_seventeen ⟨x,hx⟩ r he hr hl hu
    subst r
    rcases h with rfl | rfl <;>
      simp only [CoreAlternative, EightClass, coreValue, emission] <;> decide

/-- The two actual post-growth labels use the same original central inlet.
Original Admissible supplies the evenness of this single source center. -/
theorem source_core_values (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+3) q) (hg : carry q (2*k+3) = 1)
    (hp : OneClass (q k) ∨ EightClass (q k)) :
    q (k+1)%2 = 0 ∧
    nextColumns q (2*k+3) (k+1) = coreValue (q k) (q (k+1)) ∧
    nextColumns q (2*k+3) (k+2) = coreValue (q k) (q (k+1)) := by
  have he : q (k+1)%2 = 0 := ha.2.2.2.2 (k+1) (by omega) (by omega)
  have hlo : carry q (k+1) = q k/10 := by
    have hbit := carry_bounded q (2*k+3) ha.2.2.1 k (by omega)
    change (q k + carry q k)/10 = q k/10
    rcases hp with (h | h) | (h | h) <;> rw [h] <;> omega
  have hl : nextColumns q (2*k+3) (k+1) = coreValue (q k) (q (k+1)) := by
    have h := next_eq_emission q (2*k+3) (k+1) ha hg (by omega) (by omega)
      (by simpa only [Nat.add_sub_cancel] using hp)
    simpa only [Nat.add_sub_cancel,
      show 2*k+3-1-(k+1) = k+1 by omega, hlo, coreValue] using h
  have hap : Admissible (2*k+4) (nextColumns q (2*k+3)) := by
    have h := NormalizationBridge.admissible_next q (2*k+3) ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hu : nextColumns q (2*k+3) (k+2) = nextColumns q (2*k+3) (k+1) := by
    have h := hap.2.2.2.1 (k+2) (by omega)
    simpa only [show 2*k+4-1-(k+2) = k+1 by omega] using h
  exact ⟨he, hl, hu.trans hl⟩

def CorePair (q : Nat → Nat) (k a : Nat) : Prop :=
  q (k+1) = a ∧ q (k+2) = a

/-- Original odd-width source, complete actual post-profile, both temporal
carry layers and exact midpoint reflection are retained throughout. -/
theorem incoming1000_core_two (q : Nat → Nat) (k : Nat)
    (ha : Admissible (2*k+3) q) (hg : carry q (2*k+3) = 1)
    (h0 : carry (nextColumns q (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns q (2*k+3)) (2*k+4)) (2*k+4) = 0)
    (hsmall : ∀ i, i < 2*k+4 → nextColumns
      (nextColumns (nextColumns q (2*k+3)) (2*k+4)) (2*k+4) i ≤ 9)
    (hk : 0 < k) (h9 : ∀ j, j < k → nextColumns q (2*k+3) (j+1) = 9) :
    k%2 = 1 ∧
      ((q (k+1) = 8 ∧ CorePair (nextColumns q (2*k+3)) k 16) ∨
        (q (k+1) = 16 ∧ CorePair (nextColumns q (2*k+3)) k 15)) := by
  let s : Nat → Nat := nextColumns q (2*k+3)
  have hap : Admissible (2*k+4) s := by
    have h := NormalizationBridge.admissible_next q (2*k+3) ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hb : NineBoundary s (2*k+4) k :=
    (incoming1000_nine_boundary q (2*k+3) ha hg h0 h1 hsmall
      k hk (by omega) h9).2
  have hp : Alternates k (q k) := by
    apply original_prefix_alternates q (2*k+3) k ha hg (by omega) hb.1 ?_ k
      (Nat.le_refl k)
    intro i hi hik
    have h := h9 (i-1) (by omega)
    simpa only [show i-1+1 = i by omega] using h
  have hclasses : OneClass (q k) ∨ EightClass (q k) := by
    by_cases he : k%2 = 0
    · exact Or.inl (by simpa only [Alternates, he, if_true] using hp)
    · exact Or.inr (by simpa only [Alternates, he, if_false] using hp)
  have hv := source_core_values q k ha hg hclasses
  have hq : ∀ i, i < 2*k+4 → s i ≤ 18 := hap.2.2.1
  have hs : ∀ i, i < 2*k+4 → s i = s (2*k+4-1-i) := hap.2.2.2.1
  let r : ProductState := profileState s (2*k+4) hq h0 (k+2) (by omega)
  have hbnd := hb.2.2 hq h0 (k+1) (by omega) (by omega) (by omega)
  have hleft : profileState s (2*k+4) hq h0 (k+1) (by omega) = 5 := hbnd.1
  have hright : profileState s (2*k+4) hq h0 (k+3) (by omega) = 10 := by
    simpa only [show 2*k+4-(k+1) = k+3 by omega] using hbnd.2
  have hfixed : reflectState r = r := by
    have h := profileState_reflected s (2*k+4) hq h0 (k+2) (by omega)
    have hh : r = reflectState r := by
      simpa only [show 2*k+4-(k+2) = k+2 by omega] using h
    exact hh.symm
  have hl0 := profile_edgeB s (2*k+4) hq hs h0 h1
    (k+1) (by omega) (hsmall (k+1) (by omega))
  have hllabel : (⟨s (k+1), by have := hq (k+1) (by omega); omega⟩ : Symbol) =
      coreSymbol (q k) (q (k+1)) := by
    apply Fin.ext
    exact hv.2.1
  have hl : edgeB (coreSymbol (q k) (q (k+1))) 5 r = true := by
    rw [hllabel, hleft] at hl0
    exact hl0
  have hu0 := profile_edgeB s (2*k+4) hq hs h0 h1
    (k+2) (by omega) (hsmall (k+2) (by omega))
  have hulabel : (⟨s (k+2), by have := hq (k+2) (by omega); omega⟩ : Symbol) =
      coreSymbol (q k) (q (k+1)) := by
    apply Fin.ext
    exact hv.2.2
  have hu : edgeB (coreSymbol (q k) (q (k+1))) r 10 = true := by
    rw [hulabel, hright] at hu0
    exact hu0
  have hcore := core_two_finite (q k) (q (k+1)) r hclasses
    (by have := ha.2.2.1 (k+1) (by omega); omega) hv.1 hfixed hl hu
  obtain ⟨hclass, _, hcases⟩ := hcore
  have hodd : k%2 = 1 := by
    by_cases he : k%2 = 0
    · have hother : OneClass (q k) := by
        simpa only [Alternates, he, if_true] using hp
      rcases hclass with h | h <;> rcases hother with h' | h' <;> omega
    · omega
  refine ⟨hodd, ?_⟩
  rcases hcases with ⟨hx, ha⟩ | ⟨hx, ha⟩
  · exact Or.inl ⟨hx, hv.2.1.trans ha, hv.2.2.trans ha⟩
  · exact Or.inr ⟨hx, hv.2.1.trans ha, hv.2.2.trans ha⟩

/-- Canonical adapter reusing the whole-word small-row bridge. -/
theorem canonical1000_core_two (n : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical n d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9) :
    k%2 = 1 ∧
      ((columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := by
  have ha := NormalizationBridge.canonical_admissible n d (2*k+3) hcan
  have hap : Admissible (2*k+4) (nextColumns (columnSum d (2*k+3)) (2*k+3)) := by
    have h := NormalizationBridge.admissible_next (columnSum d (2*k+3)) (2*k+3) ha
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using h
  have hp := (FullWordPath.canonical_incoming1000_iff n d (2*k+3) hcan hg).mpr
    ⟨h0,h1,h2,hpal⟩
  have hsmall := (FullWordPath.closed_path_sound
    (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) hap.2.2.2.1 hp).2.2
  exact incoming1000_core_two (columnSum d (2*k+3)) k ha hg h0 h1 hsmall hk h9

/-- Same actual orbit and same fourth-output palindrome; no first-hit claim. -/
theorem actual1961000_core_two (t : Nat) (d : Nat → Nat) (k : Nat)
    (hcan : Canonical (orbit 196 t) d (2*k+3))
    (hg : carry (columnSum d (2*k+3)) (2*k+3) = 1)
    (h0 : carry (nextColumns (columnSum d (2*k+3)) (2*k+3)) (2*k+4) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d (2*k+3)) (2*k+3))
      (2*k+4)) (2*k+4) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d (2*k+3))
      (2*k+3)) (2*k+4)) (2*k+4)) (2*k+4) = 0)
    (hpal : Palindrome (orbit 196 (t+4)))
    (hk : 0 < k)
    (h9 : ∀ j, j < k → nextColumns (columnSum d (2*k+3)) (2*k+3) (j+1) = 9) :
    k%2 = 1 ∧
      ((columnSum d (2*k+3) (k+1) = 8 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 16) ∨
       (columnSum d (2*k+3) (k+1) = 16 ∧
        CorePair (nextColumns (columnSum d (2*k+3)) (2*k+3)) k 15)) := by
  apply canonical1000_core_two (orbit 196 t) d k hcan hg h0 h1 h2 ?_ hk h9
  simpa only [show t+4 = (((t+1)+1)+1)+1 by omega, orbit] using hpal

#print axioms core_two_finite
#print axioms source_core_values
#print axioms incoming1000_core_two
#print axioms canonical1000_core_two
#print axioms actual1961000_core_two
end P196.Actual196NongrowthAdjacency.Incoming1000CoreTwo
