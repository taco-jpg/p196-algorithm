import CompactSpatialTwelveExtensionNecessary
import Lean.PrivateName

/-! Complete source-profile data for the SAME first incoming column.
The arbitrary terminal word retains all120 even-time choices. The preceding
necessity result supplies the actual column and target; the accepted
constructor is reused to identify the actual source profile. -/
namespace Rec0Rotation.CompactSpatialTwelveSourceInverse
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Lean in
macro "twelveSourceOriginalPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase)
open Lean in
macro "twelveSourceOriginalNext" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveExtension
    `Rec0Rotation.CompactSpatialTwelveExtension.column_next)

/-- With the same coefficient pair and target port, an even step needs only
its actual low carry; at an odd step that low carry is itself determined. -/
private theorem source_unique (t x y : Nat) (p0 p1 q : Port)
    (h0 : Step t p0 x y q) (h1 : Step t p1 x y q)
    (heven : t%2=0 → p0.lo=p1.lo) : p0=p1 := by
  rcases h0 with ⟨v0,_,_,lo0,hi0,emit0,_⟩
  rcases h1 with ⟨v1,_,_,lo1,hi1,emit1,_⟩
  have hh : p0.hi=p1.hi := hi0.symm.trans hi1
  have hl : p0.lo=p1.lo := by
    by_cases ht : t%2=0
    · exact heven ht
    · have ha : t%4≠0 := by omega
      simp [Emit,W20ScalarT240.clock,W20ScalarT240.advance,ht,ha] at emit0 emit1
      omega
  have hd : p0.delay=p1.delay := by
    by_cases ht : t%2=0
    · by_cases ha : t%4=0
      · have e0 : (x+p0.lo)%10=p0.delay := by
          simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,ht,ha] using emit0
        have e1 : (x+p1.lo)%10=p1.delay := by
          simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,ht,ha] using emit1
        rw [hl] at e0
        exact e0.symm.trans e1
      · have e0 : (x+p0.lo)%10+p0.delay=y := by
          simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,ht,ha] using emit0
        have e1 : (x+p1.lo)%10+p1.delay=y := by
          simpa [Emit,W20ScalarT240.clock,W20ScalarT240.advance,ht,ha] using emit1
        rw [hl] at e0
        omega
    · have hz : W20ScalarT240.clock t=0 := by simp [W20ScalarT240.clock,ht]
      exact (v0.2.2.2 hz).trans (v1.2.2.2 hz).symm
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  change l0=l1 at hl
  change h0=h1 at hh
  change d0=d1 at hd
  cases hl
  cases hh
  cases hd
  rfl

private theorem source_low_six (b : Fin 2) (p : Port)
    (h : Step 6 p 8 (13+5*b.val) ⟨0,0,8⟩) : b.val≤p.lo := by
  have hb:=b.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem source_low_ten (an : Fin 2) (p : Port)
    (h : Step 10 p 1 (1+5*an.val) ⟨0,1,2⟩) : p.lo≤an.val := by
  have ha:=an.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem even_source_low (a an b l : Fin 2) (r : Phase12)
    (h : r.val%2=0) : (sourcePort a an b l r).lo=l.val := by
  rcases r with ⟨r,hr⟩
  change r%2=0 at h
  have hc : r=0 ∨ r=2 ∨ r=4 ∨ r=6 ∨ r=8 ∨ r=10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cap_step_at_phase (A B : TwelveBlock → Fin 2) (p : Profile)
    (h : Link p (capColumn A B) (centerProfile A B)) (i : Time) :
    Step (phase i).val (p i)
      (coefficient (A (block i)) (A (nextBlock (block i))) (B (block i)) (phase i))
      (nextCoefficient (A (block i)) (A (nextBlock (block i))) (B (block i)) (phase i))
      (portFamily (phase i).val (terminalBit (A (block i)) (B (block i)) (phase i))) := by
  have hs : Step i.val (p i) (capColumn A B i) (capColumn A B (tick i))
      (centerProfile A B i) := h i
  rw [twelveSourceOriginalNext A B i] at hs
  have hf := (twelveSourceOriginalPhase i.val (p i) (centerProfile A B i)
    (capColumn A B i)
    (nextCoefficient (A (block i)) (A (nextBlock (block i))) (B (block i)) (phase i))).mp hs
  apply (twelveSourceOriginalPhase (phase i).val (p i)
    (portFamily (phase i).val (terminalBit (A (block i)) (B (block i)) (phase i)))
    (coefficient (A (block i)) (A (nextBlock (block i))) (B (block i)) (phase i))
    (nextCoefficient (A (block i)) (A (nextBlock (block i))) (B (block i)) (phase i))).mpr
  have hfour : (i.val%12)%4=i.val%4 := by omega
  simpa only [capColumn,centerProfile,phase,portFamily,Nat.mod_mod,hfour] using hf

/-- Necessary and sufficient first-cap data, retaining the SAME actual p and x.
The low word is the actual source low carry at every time, including the
239-to-zero seam. No donor attachment or whole-core return is assumed. -/
theorem incoming_cap_iff (E : Time → Fin 2) (p : Profile) (x : Column) :
    Link p x (fullCenterProfile E) ↔
    ∃ L : Time → Fin 2,
      p=capProfile (firstWord E) (ninthWord E) L ∧
      x=capColumn (firstWord E) (ninthWord E) ∧
      fullCenterProfile E=centerProfile (firstWord E) (ninthWord E) ∧
      (∀ i, (L i).val=(p i).lo) ∧
      (∀ i, (phase i).val=6 → (ninthWord E (block i)).val≤(L i).val) ∧
      (∀ i, (phase i).val=10 →
        (L i).val≤(firstWord E (nextBlock (block i))).val) := by
  constructor
  · intro h
    rcases incoming_column_and_target E p x h with ⟨hx,hq⟩
    have hc : Link p (capColumn (firstWord E) (ninthWord E))
        (centerProfile (firstWord E) (ninthWord E)) := by
      simpa only [hx,hq] using h
    have hlo (i : Time) : (p i).lo<2 := by
      have hb : (p i).lo≤1 := (h i).1.1
      omega
    let L : Time → Fin 2 := fun i => ⟨(p i).lo,hlo i⟩
    have h6 (i : Time) (hi : (phase i).val=6) :
        (ninthWord E (block i)).val≤(L i).val := by
      have hs := cap_step_at_phase (firstWord E) (ninthWord E) p hc i
      have hr : phase i=(6 : Phase12) := Fin.ext hi
      rw [hr] at hs
      have hf : Step 6 (p i) 8 (13+5*(ninthWord E (block i)).val) ⟨0,0,8⟩ := by
        simpa [coefficient,nextCoefficient,nextPhase,terminalBit,portFamily] using hs
      exact source_low_six (ninthWord E (block i)) (p i) hf
    have h10 (i : Time) (hi : (phase i).val=10) :
        (L i).val≤(firstWord E (nextBlock (block i))).val := by
      have hs := cap_step_at_phase (firstWord E) (ninthWord E) p hc i
      have hr : phase i=(10 : Phase12) := Fin.ext hi
      rw [hr] at hs
      have hf : Step 10 (p i) 1
          (1+5*(firstWord E (nextBlock (block i))).val) ⟨0,1,2⟩ := by
        simpa [coefficient,nextCoefficient,nextPhase,terminalBit,portFamily] using hs
      exact source_low_ten (firstWord E (nextBlock (block i))) (p i) hf
    have hn := extension_link (firstWord E) (ninthWord E) L h6 h10
    have hp : p=capProfile (firstWord E) (ninthWord E) L := by
      funext i
      apply source_unique i.val (capColumn (firstWord E) (ninthWord E) i)
        (capColumn (firstWord E) (ninthWord E) (tick i))
        (p i) (capProfile (firstWord E) (ninthWord E) L i)
        (centerProfile (firstWord E) (ninthWord E) i) (hc i) (hn i)
      intro he
      have hphase : (phase i).val%2=0 := by
        dsimp only [phase]
        omega
      change (L i).val =
        (sourcePort (firstWord E (block i)) (firstWord E (nextBlock (block i)))
          (ninthWord E (block i)) (L i) (phase i)).lo
      exact (even_source_low (firstWord E (block i))
        (firstWord E (nextBlock (block i))) (ninthWord E (block i))
        (L i) (phase i) hphase).symm
    exact ⟨L,hp,hx,hq,fun _ => rfl,h6,h10⟩
  · rintro ⟨L,hp,hx,hq,_,h6,h10⟩
    rw [hp,hx,hq]
    exact extension_link (firstWord E) (ninthWord E) L h6 h10

#print axioms incoming_cap_iff
end Rec0Rotation.CompactSpatialTwelveSourceInverse
