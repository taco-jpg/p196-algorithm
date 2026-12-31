import P196.OriginalArithmeticGuard.GrowingCollarThirdStep
import P196.TemplateCertificates.UniformTemplates.Model

/-! Literal one-counter view of the existing third growing-collar image.
Both mirrored stock runs use the SAME counter. The normalization statements
use the existing Agent8 operations; no folded-step alias or renewal edge is
assumed. SOURCE_ONLY_NOT_COMPILED. -/
namespace P196.OriginalArithmeticGuard.GrowingCollarUniformView

open PaperUniformTemplates
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.GrowingCollarThirdStep

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def collarTemplate (a b h : Nat) : Template 1 where
  letters := fun _ => 18
  blocks := fun _ => [2*a-9,2*a]
  tail := [2*b+1,lateCap b h]
  center := []

def counter (n : Nat) : Fin 1 → Nat := fun _ => n

theorem template_half (a b h n : Nat) :
    (collarTemplate a b h).half (counter n) =
      (afterNearFullWord a b h n).pairs := by
  simp only [Template.half,literalHalf,collarTemplate,counter,afterNearFullWord,
    List.append_assoc]

/-- The actual full folded coefficient word, with equal mirrored stock. -/
theorem template_fullCoefficients (a b h n : Nat) :
    (collarTemplate a b h).word (counter n) =
      fullCoefficients (afterNearFullWord a b h n) := by
  simp only [Template.word,template_half,collarTemplate,fullCoefficients,
    afterNearFullWord,Option.toList_none,List.append_nil]

theorem template_bounded (a b h : Nat)
    (ha5 : 5≤a) (ha9 : a≤9) (hb5 : 5≤b) (hb8 : b≤8)
    (hh : h=5 ∨ h=7 ∨ h=8) :
    (collarTemplate a b h).Bounded 2 := by
  have hcap : lateCap b h≤18 := by
    rcases hh with rfl|rfl|rfl <;> simp [lateCap] <;> omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    change 18≤18
    exact Nat.le_refl 18
  · intro i
    constructor
    · change [2*a-9,2*a].length≤2
      decide
    · intro z hz
      change z∈[2*a-9,2*a] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> omega
  · change [2*b+1,lateCap b h].length≤2
    decide
  · intro z hz
    change z∈[2*b+1,lateCap b h] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · omega
    · exact hcap
  · change ([] : List Nat).length≤2
    decide
  · intro z hz
    exact False.elim (List.not_mem_nil hz)

theorem template_valid (a b h : Nat)
    (ha5 : 5≤a) (ha9 : a≤9) (hb5 : 5≤b) (hb8 : b≤8)
    (hh : h=5 ∨ h=7 ∨ h=8) :
    (collarTemplate a b h).Valid 2 := by
  refine ⟨template_bounded a b h ha5 ha9 hb5 hb8 hh,?_,?_⟩
  · simp [Template.CenterGood,collarTemplate]
  · change 0<2*a-9
    omega

/-- The positive stock may be one; zero emitted tails remain in the
existing computed segment list. No output segment is silently removed. -/
theorem literal_normalization (a b h n : Nat)
    (ha5 : 5≤a) (ha9 : a≤9) (hb5 : 5≤b) (hb8 : b≤8)
    (hh : h=5 ∨ h=7 ∨ h=8) (hn : 0<n) :
    Agent8.normalize (fullCoefficients (afterNearFullWord a b h n)) 0 =
      expand (normalizeSegments (collarTemplate a b h).segments 0) (counter n) := by
  have hb := Template.segments_bound (collarTemplate a b h) 2
    (template_bounded a b h ha5 ha9 hb5 hb8 hh)
  have hp := Template.segments_positive (collarTemplate a b h) (counter n)
    (fun _ => hn)
  have he := normalizeSegments_spec (collarTemplate a b h).segments 0
    (counter n) hb (by decide) hp
  simpa only [Template.segments_expand,template_fullCoefficients] using he

/-- The terminal carry is the existing scan's computed bit. -/
theorem literal_fixedDigits_and_carry (a b h n : Nat)
    (ha5 : 5≤a) (ha9 : a≤9) (hb5 : 5≤b) (hb8 : b≤8)
    (hh : h=5 ∨ h=7 ∨ h=8) (hn : 0<n) :
    Agent8.fixedDigits (fullCoefficients (afterNearFullWord a b h n)) 0 =
      expand (scanSegments (collarTemplate a b h).segments 0).1 (counter n) ∧
    Agent8.terminalCarry (fullCoefficients (afterNearFullWord a b h n)) 0 =
      (scanSegments (collarTemplate a b h).segments 0).2 := by
  have hb := Template.segments_bound (collarTemplate a b h) 2
    (template_bounded a b h ha5 ha9 hb5 hb8 hh)
  have hp := Template.segments_positive (collarTemplate a b h) (counter n)
    (fun _ => hn)
  have he := scanSegments_spec (collarTemplate a b h).segments 0
    (counter n) hb (by decide) hp
  simpa only [Template.segments_expand,template_fullCoefficients] using he

/-- This is the literal Agent8 step on the same full coefficient word.
An equality to the original folded step requires its separate existing
bridge; this statement does not silently identify the declarations. -/
theorem literal_Agent8_step (a b h n : Nat)
    (ha5 : 5≤a) (ha9 : a≤9) (hb5 : 5≤b) (hb8 : b≤8)
    (hh : h=5 ∨ h=7 ∨ h=8) (hn : 0<n) :
    Agent8.stepWord (fullCoefficients (afterNearFullWord a b h n)) =
      Agent8.pair (expand (normalizeSegments (collarTemplate a b h).segments 0)
        (counter n)) := by
  change Agent8.pair (Agent8.normalize
    (fullCoefficients (afterNearFullWord a b h n)) 0) = _
  rw [literal_normalization a b h n ha5 ha9 hb5 hb8 hh hn]

#print axioms template_half
#print axioms template_fullCoefficients
#print axioms template_bounded
#print axioms template_valid
#print axioms literal_normalization
#print axioms literal_fixedDigits_and_carry
#print axioms literal_Agent8_step

end P196.OriginalArithmeticGuard.GrowingCollarUniformView
