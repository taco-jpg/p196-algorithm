import CompactSpatialTwelveSourceInverse
import CompactSpatialTwelveSecondNecessary
import CompactSpatialTwelveSecondExtension
import Lean.PrivateName

/-! Exact source/column data for the same second incoming Link.
The five block words are recovered from the actual first source low carries.
All twenty blocks and the original Time240 seam are retained. -/
namespace Rec0Rotation.CompactSpatialTwelveSecondSourceInverse
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveSourceInverse
open Rec0Rotation.CompactSpatialTwelveSecondNecessary
open Rec0Rotation.CompactSpatialTwelveSecondExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Lean in
macro "twelveSecondInverseSample" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSecondNecessary
    `Rec0Rotation.CompactSpatialTwelveSecondNecessary.second_step_at)
open Lean in
macro "twelveSecondInverseBlock" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSecondNecessary
    `Rec0Rotation.CompactSpatialTwelveSecondNecessary.block_at)
open Lean in
macro "twelveSecondInversePhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSecondNecessary
    `Rec0Rotation.CompactSpatialTwelveSecondNecessary.phase_at)
open Lean in
macro "twelveSecondInverseDecompose" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveExtensionNecessary
    `Rec0Rotation.CompactSpatialTwelveExtensionNecessary.index_decompose)
open Lean in
macro "twelveSecondInverseOriginalPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase)
open Lean in
macro "twelveSecondInverseNext" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSecondExtension
    `Rec0Rotation.CompactSpatialTwelveSecondExtension.column_next)
open Lean in
macro "twelveSecondInverseUnique" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveSourceInverse
    `Rec0Rotation.CompactSpatialTwelveSourceInverse.source_unique)

def lowWord (L : Time → Fin 2) (r : Phase12) : TwelveBlock → Fin 2 :=
  fun j => L (atTime j r)

private theorem bit_values (v : Fin 2) : v.val=0 ∨ v.val=1 := by
  have hv:=v.isLt
  omega

private theorem step_at (B C D E F : TwelveBlock → Fin 2)
    {p : Profile} {x : Column}
    (h : Link p x (innerProfile B C D E F)) (j : TwelveBlock) (r : Phase12) :
    Step r.val (p (atTime j r)) (x (atTime j r))
      (x (if r.val=11 then atTime (nextBlock j) 0 else atTime j (nextPhase r)))
      (sourcePort 1 1 (B j) (firstLow (C j) (D j) (E j) (F j) r) r) := by
  have hs := twelveSecondInverseSample (fun _ => 1) B (innerLow C D E F) h j r
  have hb := twelveSecondInverseBlock j r
  have hp := twelveSecondInversePhase j r
  simpa only [innerLow,hb,hp] using hs

private theorem anchor_ten (f : Fin 2) (p : Port) (x y : Nat)
    (h : Step 10 p x y ⟨f.val,0,5-f.val⟩) : x=5+9*f.val := by
  rcases bit_values f with hf | hf <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hf] at h ⊢ <;> omega

private theorem anchor_six (b d : Fin 2) (p : Port) (x y : Nat)
    (h : Step 6 p x y ⟨d.val,0,5+5*b.val-d.val⟩) :
    b.val≤d.val ∧ x=5+9*d.val-5*b.val := by
  rcases bit_values b with hb | hb <;>
    rcases bit_values d with hd | hd <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hb,hd] at h ⊢ <;> omega

private theorem odd_one_pair (p : Port) (x y : Nat)
    (h : Step 1 p x y ⟨1,1,0⟩) (hy : 0<y) :
    10≤x ∧ 2*x+p.lo=y+19 := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem coefficient_nine (f : Fin 2) (p : Port) (x y : Nat)
    (h : Step 9 p x y ⟨1,1,0⟩) (hy : y=5+9*f.val) :
    x=12+4*f.val := by
  have hs : Step 1 p x y ⟨1,1,0⟩ := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance] using h
  have hp := odd_one_pair p x y hs (by omega)
  have hb : p.lo≤1 := h.1.1
  rcases bit_values f with hf | hf <;> omega

private theorem coefficient_eight (b e f : Fin 2) (p : Port) (x y : Nat)
    (h : Step 8 p x y ⟨e.val,b.val,8-b.val+e.val⟩)
    (hy : y=12+4*f.val) : x=4+4*f.val+9*e.val := by
  have hh : p.hi=0 ∨ p.hi=1 := by
    have hb : p.hi≤1 := h.1.2.1
    omega
  rcases bit_values b with hb | hb <;>
    rcases bit_values e with he | he <;>
    rcases bit_values f with hf | hf <;>
    rcases hh with hh | hh <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hb,he,hf,hh] at h hy ⊢ <;> omega

private theorem coefficient_seven (b d e f : Fin 2) (p6 p7 : Port)
    (x6 x7 x8 : Nat)
    (h6 : Step 6 p6 x6 x7 ⟨d.val,0,5+5*b.val-d.val⟩)
    (h7 : Step 7 p7 x7 x8 ⟨1-b.val,1,0⟩)
    (hx8 : x8=4+4*f.val+9*e.val) :
    e.val≤b.val ∧ x7=11-10*b.val+2*f.val+5*e.val := by
  rcases anchor_six b d p6 x6 x7 h6 with ⟨hbd,hx6⟩
  rw [hx6] at h6
  have hl : p7.lo=0 ∨ p7.lo=1 := by
    have hb : p7.lo≤1 := h7.1.1
    omega
  rcases bit_values b with hb | hb <;>
    rcases bit_values d with hd | hd <;>
    rcases bit_values e with he | he <;>
    rcases bit_values f with hf | hf <;>
    rcases hl with hl | hl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hb,hd,he,hf,hl] at h6 h7 hbd hx8 ⊢ <;> omega

private theorem coefficient_five (b d : Fin 2) (p : Port) (x y : Nat)
    (h : Step 5 p x y ⟨1,1,0⟩)
    (hbd : b.val≤d.val) (hy : y=5+9*d.val-5*b.val) :
    x=12+4*d.val-2*b.val := by
  have hs : Step 1 p x y ⟨1,1,0⟩ := by
    simpa [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance] using h
  have hb:=b.isLt
  have hd:=d.isLt
  have hp := odd_one_pair p x y hs (by omega)
  have hl : p.lo≤1 := h.1.1
  rcases bit_values b with hbc | hbc <;>
    rcases bit_values d with hdc | hdc <;> omega

private theorem coefficient_four (b c d : Fin 2) (p : Port) (x y : Nat)
    (h : Step 4 p x y ⟨c.val,1,7+c.val⟩)
    (hbd : b.val≤d.val) (hy : y=12+4*d.val-2*b.val) :
    x=4+9*c.val+4*d.val-2*b.val := by
  have hh : p.hi=0 ∨ p.hi=1 := by
    have hb : p.hi≤1 := h.1.2.1
    omega
  rcases bit_values b with hb | hb <;>
    rcases bit_values c with hc | hc <;>
    rcases bit_values d with hd | hd <;>
    rcases hh with hh | hh <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hb,hc,hd,hh] at h hbd hy ⊢ <;> omega

private theorem coefficient_three (b c d : Fin 2) (p : Port) (x y : Nat)
    (h : Step 3 p x y ⟨0,0,0⟩)
    (hy : y=4+9*c.val+4*d.val-2*b.val) :
    x=2+4*c.val+2*d.val-b.val := by
  rcases bit_values b with hb | hb <;>
    rcases bit_values c with hc | hc <;>
    rcases bit_values d with hd | hd <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hb,hc,hd] at h hy ⊢ <;> omega

private theorem block_data (B C D E F : TwelveBlock → Fin 2)
    {p : Profile} {x : Column} (h : Link p x (innerProfile B C D E F))
    (j : TwelveBlock) :
    (B j).val≤(D j).val ∧ (E j).val≤(B j).val ∧
    ∀ r : Phase12,
      x (atTime j r)=secondCoefficient r (B j) (C j) (D j) (E j) (F j) := by
  have hh := second_incoming_forced_data (fun _ => 1) B
    (innerLow C D E F) p x h
  rcases hh.2 j with ⟨_,_,hx0,hx1,hx2,hx11,_,_,_,_,_⟩
  have h3 : Step 3 (p (atTime j 3)) (x (atTime j 3))
      (x (atTime j 4)) ⟨0,0,0⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 3
  have h4 : Step 4 (p (atTime j 4)) (x (atTime j 4))
      (x (atTime j 5)) ⟨(C j).val,1,7+(C j).val⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 4
  have h5 : Step 5 (p (atTime j 5)) (x (atTime j 5))
      (x (atTime j 6)) ⟨1,1,0⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 5
  have h6 : Step 6 (p (atTime j 6)) (x (atTime j 6))
      (x (atTime j 7)) ⟨(D j).val,0,5+5*(B j).val-(D j).val⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 6
  have h7 : Step 7 (p (atTime j 7)) (x (atTime j 7))
      (x (atTime j 8)) ⟨1-(B j).val,1,0⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 7
  have h8 : Step 8 (p (atTime j 8)) (x (atTime j 8))
      (x (atTime j 9)) ⟨(E j).val,(B j).val,8-(B j).val+(E j).val⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 8
  have h9 : Step 9 (p (atTime j 9)) (x (atTime j 9))
      (x (atTime j 10)) ⟨1,1,0⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 9
  have h10 : Step 10 (p (atTime j 10)) (x (atTime j 10))
      (x (atTime j 11)) ⟨(F j).val,0,5-(F j).val⟩ := by
    simpa [sourcePort,firstLow,nextPhase] using step_at B C D E F h j 10
  have hx10 := anchor_ten (F j) (p (atTime j 10))
    (x (atTime j 10)) (x (atTime j 11)) h10
  have hx9 := coefficient_nine (F j) (p (atTime j 9))
    (x (atTime j 9)) (x (atTime j 10)) h9 hx10
  have hx8 := coefficient_eight (B j) (E j) (F j) (p (atTime j 8))
    (x (atTime j 8)) (x (atTime j 9)) h8 hx9
  rcases anchor_six (B j) (D j) (p (atTime j 6))
    (x (atTime j 6)) (x (atTime j 7)) h6 with ⟨hbd,hx6⟩
  rcases coefficient_seven (B j) (D j) (E j) (F j)
    (p (atTime j 6)) (p (atTime j 7))
    (x (atTime j 6)) (x (atTime j 7)) (x (atTime j 8)) h6 h7 hx8 with ⟨heb,hx7⟩
  have hx5 := coefficient_five (B j) (D j) (p (atTime j 5))
    (x (atTime j 5)) (x (atTime j 6)) h5 hbd hx6
  have hx4 := coefficient_four (B j) (C j) (D j) (p (atTime j 4))
    (x (atTime j 4)) (x (atTime j 5)) h4 hbd hx5
  have hx3 := coefficient_three (B j) (C j) (D j) (p (atTime j 3))
    (x (atTime j 3)) (x (atTime j 4)) h3 hx4
  refine ⟨hbd,heb,?_⟩
  rintro ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
      r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · change x (atTime j 0)=12
    exact hx0
  · change x (atTime j 1)=6
    exact hx1
  · change x (atTime j 2)=12
    exact hx2
  · change x (atTime j 3)=2+4*(C j).val+2*(D j).val-(B j).val
    exact hx3
  · change x (atTime j 4)=4+9*(C j).val+4*(D j).val-2*(B j).val
    exact hx4
  · change x (atTime j 5)=12+4*(D j).val-2*(B j).val
    exact hx5
  · change x (atTime j 6)=5+9*(D j).val-5*(B j).val
    exact hx6
  · change x (atTime j 7)=11-10*(B j).val+2*(F j).val+5*(E j).val
    exact hx7
  · change x (atTime j 8)=4+4*(F j).val+9*(E j).val
    exact hx8
  · change x (atTime j 9)=12+4*(F j).val
    exact hx9
  · change x (atTime j 10)=5+9*(F j).val
    exact hx10
  · change x (atTime j 11)=6
    exact hx11

private theorem column_data (B C D E F : TwelveBlock → Fin 2)
    {p : Profile} {x : Column} (h : Link p x (innerProfile B C D E F)) :
    (∀ j, (B j).val≤(D j).val) ∧
    (∀ j, (E j).val≤(B j).val) ∧
    x=outerColumn B C D E F := by
  refine ⟨fun j => (block_data B C D E F h j).1,
    fun j => (block_data B C D E F h j).2.1,?_⟩
  funext i
  have hd := (block_data B C D E F h (block i)).2.2 (phase i)
  have hi := twelveSecondInverseDecompose i
  change x i=secondCoefficient (phase i) (B (block i)) (C (block i))
    (D (block i)) (E (block i)) (F (block i))
  simpa only [hi] using hd

private theorem step_at_phase (B C D E F : TwelveBlock → Fin 2)
    {p : Profile} (h : Link p (outerColumn B C D E F) (innerProfile B C D E F))
    (i : Time) :
    Step (phase i).val (p i)
      (secondCoefficient (phase i) (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)))
      (secondCoefficient (nextPhase (phase i)) (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)))
      (sourcePort 1 1 (B (block i))
        (firstLow (C (block i)) (D (block i)) (E (block i)) (F (block i)) (phase i))
        (phase i)) := by
  have hs : Step i.val (p i) (outerColumn B C D E F i)
      (outerColumn B C D E F (tick i)) (innerProfile B C D E F i) := h i
  rw [twelveSecondInverseNext B C D E F i] at hs
  have hp := (twelveSecondInverseOriginalPhase i.val (p i)
    (innerProfile B C D E F i) (outerColumn B C D E F i)
    (secondCoefficient (nextPhase (phase i)) (B (block i)) (C (block i))
      (D (block i)) (E (block i)) (F (block i)))).mp hs
  apply (twelveSecondInverseOriginalPhase (phase i).val (p i)
    (sourcePort 1 1 (B (block i))
      (firstLow (C (block i)) (D (block i)) (E (block i)) (F (block i)) (phase i))
      (phase i))
    (secondCoefficient (phase i) (B (block i)) (C (block i))
      (D (block i)) (E (block i)) (F (block i)))
    (secondCoefficient (nextPhase (phase i)) (B (block i)) (C (block i))
      (D (block i)) (E (block i)) (F (block i)))).mpr
  have hfour : (phase i).val%4=i.val%4 := by
    dsimp only [phase]
    omega
  change Step (i.val%4) (p i)
    (secondCoefficient (phase i) (B (block i)) (C (block i))
      (D (block i)) (E (block i)) (F (block i)))
    (secondCoefficient (nextPhase (phase i)) (B (block i)) (C (block i))
      (D (block i)) (E (block i)) (F (block i)))
    (sourcePort 1 1 (B (block i))
      (firstLow (C (block i)) (D (block i)) (E (block i)) (F (block i)) (phase i))
      (phase i)) at hp
  simpa only [hfour] using hp

private theorem low_two (b c d : Fin 2) (p : Port)
    (hbd : b.val≤d.val)
    (h : Step 2 p 12 (2+4*c.val+2*d.val-b.val) ⟨1,1,3⟩) :
    p.lo≤4*c.val+2*d.val-b.val := by
  have hb:=b.isLt
  have hc:=c.isLt
  have hd:=d.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem low_six (b d e f : Fin 2) (p : Port)
    (hbd : b.val≤d.val)
    (h : Step 6 p (5+9*d.val-5*b.val) (11-10*b.val+2*f.val+5*e.val)
      ⟨d.val,0,5+5*b.val-d.val⟩) : b.val≤p.lo := by
  have hlo : (5+9*d.val-5*b.val+p.lo)/10=d.val := h.2.2.2.1
  have hb : p.lo≤1 := h.1.1
  rcases bit_values b with hbc | hbc <;>
    rcases bit_values d with hdc | hdc <;>
    simp only [hbc,hdc] at hlo hbd ⊢ <;> omega

private theorem even_second_low (b c d e f m : Fin 2) (r : Phase12)
    (hr : r.val%2=0) : (secondPort r b c d e f m).lo=m.val := by
  rcases r with ⟨r,hrlt⟩
  change r%2=0 at hr
  have hc : r=0 ∨ r=2 ∨ r=4 ∨ r=6 ∨ r=8 ∨ r=10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The five-word constructor is exhaustive for the SAME incoming p/x.
The witness M is the actual source low carry, not an unrelated choice. -/
theorem incoming_second_iff (B C D E F : TwelveBlock → Fin 2)
    (p : Profile) (x : Column) :
    Link p x (innerProfile B C D E F) ↔
    (∀ j, (B j).val≤(D j).val) ∧
    (∀ j, (E j).val≤(B j).val) ∧
    ∃ M : Time → Fin 2,
      p=outerProfile B C D E F M ∧ x=outerColumn B C D E F ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, (phase i).val=2 →
        (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val) ∧
      (∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) := by
  constructor
  · intro h
    rcases column_data B C D E F h with ⟨hBD,hEB,hx⟩
    let M : Time → Fin 2 := fun i =>
      ⟨(p i).lo,by have hv : (p i).lo≤1 := (h i).1.1; omega⟩
    have hM (i : Time) : (M i).val=(p i).lo := rfl
    have ha : Link p (outerColumn B C D E F) (innerProfile B C D E F) := by
      simpa only [hx] using h
    have h2 : ∀ i, (phase i).val=2 →
        (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val := by
      intro i hi
      have hr : phase i=2 := Fin.ext hi
      have hs := step_at_phase B C D E F ha i
      have ht : Step 2 (p i) 12
          (2+4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
          ⟨1,1,3⟩ := by
        simpa [hr,secondCoefficient,sourcePort,firstLow,nextPhase] using hs
      have hb := low_two (B (block i)) (C (block i)) (D (block i))
        (p i) (hBD (block i)) ht
      simpa only [hM i] using hb
    have h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val := by
      intro i hi
      have hr : phase i=6 := Fin.ext hi
      have hs := step_at_phase B C D E F ha i
      have ht : Step 6 (p i) (5+9*(D (block i)).val-5*(B (block i)).val)
          (11-10*(B (block i)).val+2*(F (block i)).val+5*(E (block i)).val)
          ⟨(D (block i)).val,0,5+5*(B (block i)).val-(D (block i)).val⟩ := by
        simpa [hr,secondCoefficient,sourcePort,firstLow,nextPhase] using hs
      have hb := low_six (B (block i)) (D (block i)) (E (block i))
        (F (block i)) (p i) (hBD (block i)) ht
      simpa only [hM i] using hb
    have hc := second_extension_link B C D E F M hBD hEB h2 h6
    have hp : p=outerProfile B C D E F M := by
      funext i
      apply twelveSecondInverseUnique i.val (outerColumn B C D E F i)
        (outerColumn B C D E F (tick i)) (p i) (outerProfile B C D E F M i)
        (innerProfile B C D E F i) (ha i) (hc i)
      intro hi
      have hr : (phase i).val%2=0 := by
        dsimp only [phase]
        omega
      exact (hM i).symm.trans
        (even_second_low (B (block i)) (C (block i)) (D (block i))
          (E (block i)) (F (block i)) (M i) (phase i) hr).symm
    exact ⟨hBD,hEB,M,hp,hx,hM,h2,h6⟩
  · rintro ⟨hBD,hEB,M,hp,hx,_,h2,h6⟩
    simpa only [hp,hx] using second_extension_link B C D E F M hBD hEB h2 h6

private theorem cap_as_inner (B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    (h0 : ∀ j, (L (atTime j 0)).val=1)
    (h2 : ∀ j, (L (atTime j 2)).val=1) :
    capProfile (fun _ => 1) B L =
      innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) := by
  have hat (j : TwelveBlock) (r : Phase12) :
      capProfile (fun _ => 1) B L (atTime j r)=
        innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8)
          (lowWord L 10) (atTime j r) := by
    have hb := twelveSecondInverseBlock j r
    have hp := twelveSecondInversePhase j r
    simp only [innerProfile,capProfile,innerLow,hb,hp]
    rcases r with ⟨r,hr⟩
    have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
        r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · change (⟨(L (atTime j 0)).val,1,3-1+(L (atTime j 0)).val⟩ : Port) =
        ⟨1,1,3-1+1⟩
      rw [h0 j]
    · rfl
    · change (⟨(L (atTime j 2)).val,1,4-(L (atTime j 2)).val⟩ : Port) =
        ⟨1,1,4-1⟩
      rw [h2 j]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  funext i
  have hi := twelveSecondInverseDecompose i
  simpa only [hi] using hat (block i) (phase i)

/-- Complete actual second-source characterization, starting with arbitrary A/L.
The recovered C,D,E,F are the actual low carries at phases4,6,8,10.
No first-link hypothesis or twelve-periodicity of the low word is added. -/
theorem incoming_cap_second_iff
    (A B : TwelveBlock → Fin 2) (L : Time → Fin 2) (p : Profile) (x : Column) :
    Link p x (capProfile A B L) ↔
    A=(fun _ => 1) ∧
    (∀ j, (L (atTime j 0)).val=1 ∧ (L (atTime j 2)).val=1) ∧
    (∀ j, (B j).val≤(lowWord L 6 j).val) ∧
    (∀ j, (lowWord L 8 j).val≤(B j).val) ∧
    ∃ M : Time → Fin 2,
      p=outerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) M ∧
      x=outerColumn B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, (phase i).val=2 →
        (M i).val≤4*(lowWord L 4 (block i)).val+
          2*(lowWord L 6 (block i)).val-(B (block i)).val) ∧
      (∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) := by
  constructor
  · intro h
    have hd := second_incoming_forced_data A B L p x h
    have h02 : ∀ j, (L (atTime j 0)).val=1 ∧ (L (atTime j 2)).val=1 :=
      fun j => ⟨(hd.2 j).1,(hd.2 j).2.1⟩
    have ht : capProfile A B L=
        innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) := by
      calc
        capProfile A B L=capProfile (fun _ => 1) B L :=
          congrArg (fun Z => capProfile Z B L) hd.1
        _=innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) :=
          cap_as_inner B L (fun j => (h02 j).1) (fun j => (h02 j).2)
    have hh : Link p x
        (innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10)) := by
      simpa only [ht] using h
    rcases (incoming_second_iff B (lowWord L 4) (lowWord L 6)
      (lowWord L 8) (lowWord L 10) p x).mp hh with ⟨hBD,hEB,hM⟩
    exact ⟨hd.1,h02,hBD,hEB,hM⟩
  · rintro ⟨hA,h02,hBD,hEB,hM⟩
    have ht : capProfile A B L=
        innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) := by
      calc
        capProfile A B L=capProfile (fun _ => 1) B L :=
          congrArg (fun Z => capProfile Z B L) hA
        _=innerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) :=
          cap_as_inner B L (fun j => (h02 j).1) (fun j => (h02 j).2)
    have hh := (incoming_second_iff B (lowWord L 4) (lowWord L 6)
      (lowWord L 8) (lowWord L 10) p x).mpr ⟨hBD,hEB,hM⟩
    simpa only [ht] using hh

#print axioms incoming_second_iff
#print axioms incoming_cap_second_iff
end Rec0Rotation.CompactSpatialTwelveSecondSourceInverse
