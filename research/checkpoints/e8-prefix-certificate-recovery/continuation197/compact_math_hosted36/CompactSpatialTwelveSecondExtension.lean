import CompactSpatialTwelveExtension

/-! A second explicit original-operator extension of the twelve-phase center.
Five binary words may vary over all twenty blocks of Time240. The same actual
column and two carry interfaces are retained; no donor-side cap is asserted. -/
namespace Rec0Rotation.CompactSpatialTwelveSecondExtension
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def firstLow (c d e f : Fin 2) (t : Phase12) : Fin 2 :=
  match t.val with
  | 0 => 1
  | 2 => 1
  | 4 => c
  | 6 => d
  | 8 => e
  | 10 => f
  | _ => 0

def innerLow (C D E F : TwelveBlock → Fin 2) : Time → Fin 2 :=
  fun i => firstLow (C (block i)) (D (block i))
    (E (block i)) (F (block i)) (phase i)

def secondCoefficient (t : Phase12) (b c d e f : Fin 2) : Nat :=
  match t.val with
  | 0 => 12
  | 1 => 6
  | 2 => 12
  | 3 => 2+4*c.val+2*d.val-b.val
  | 4 => 4+9*c.val+4*d.val-2*b.val
  | 5 => 12+4*d.val-2*b.val
  | 6 => 5+9*d.val-5*b.val
  | 7 => 11-10*b.val+2*f.val+5*e.val
  | 8 => 4+4*f.val+9*e.val
  | 9 => 12+4*f.val
  | 10 => 5+9*f.val
  | _ => 6

def secondPort (t : Phase12) (b c d e f m : Fin 2) : Port :=
  match t.val with
  | 0 => ⟨m.val,1,2+m.val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨m.val,1,4*c.val+2*d.val-b.val-m.val⟩
  | 3 => ⟨c.val,0,0⟩
  | 4 => ⟨m.val,c.val,4+4*d.val-2*b.val-c.val+m.val⟩
  | 5 => ⟨d.val-b.val,1,0⟩
  | 6 => ⟨m.val,d.val-b.val,6-5*b.val+2*f.val+5*e.val+d.val-m.val⟩
  | 7 => ⟨1-e.val,1-b.val,0⟩
  | 8 => ⟨m.val,e.val,4+4*f.val-e.val+m.val⟩
  | 9 => ⟨f.val,1,0⟩
  | 10 => ⟨m.val,f.val,1+f.val-m.val⟩
  | _ => ⟨0,0,0⟩

def localRow (t : Phase12) (b c d e f : Fin 2) : List Nat :=
  Rec0Rotation.CompactSpatialTwelveExtension.frame (secondCoefficient t b c d e f)
    (Rec0Rotation.CompactSpatialTwelveExtension.frame (coefficient 1 1 b t) (terminalRow t.val))

private def sampled {α : Type}
    (g : Phase12 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → α)
    (B C D E F : TwelveBlock → Fin 2) : Time → α :=
  fun i => g (phase i) (B (block i)) (C (block i))
    (D (block i)) (E (block i)) (F (block i))

def outerColumn (B C D E F : TwelveBlock → Fin 2) : Column :=
  sampled secondCoefficient B C D E F

def outerProfile (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2) : Profile :=
  fun i => secondPort (phase i) (B (block i)) (C (block i))
    (D (block i)) (E (block i)) (F (block i)) (M i)

def innerProfile (B C D E F : TwelveBlock → Fin 2) : Profile :=
  capProfile (fun _ => 1) B (innerLow C D E F)

def outerRow (B C D E F : TwelveBlock → Fin 2) : Time → List Nat :=
  sampled localRow B C D E F

private theorem finite_second_extension :
    ∀ t : Phase12, ∀ b c d e f m : Fin 2,
      b.val≤d.val → e.val≤b.val →
      (t.val=2 → m.val≤4*c.val+2*d.val-b.val) →
      (t.val=6 → b.val≤m.val) →
      Step t.val (secondPort t b c d e f m)
        (secondCoefficient t b c d e f)
        (secondCoefficient (nextPhase t) b c d e f)
        (sourcePort 1 1 b (firstLow c d e f t) t) ∧
      compactOK t.val (secondPort t b c d e f m) (localRow t b c d e f)=true ∧
      compactStep t.val (secondPort t b c d e f m) (localRow t b c d e f)=
        localRow (nextPhase t) b c d e f ∧
      (localRow t b c d e f).reverse=localRow t b c d e f ∧
      (localRow t b c d e f).length=4+terminalWidth t.val ∧
      (localRow t b c d e f).all (fun x => decide (x≤18))=true ∧
      ((localRow t b c d e f).drop 2).take (terminalWidth t.val)=terminalRow t.val := by
  have hcases (z : Fin 2) : z=0 ∨ z=1 := by
    have hz : z.val<2 := z.isLt
    have hv : z.val=0 ∨ z.val=1 := by omega
    rcases hv with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  intro t b c d e f m
  rcases hcases b with rfl | rfl <;>
    rcases hcases c with rfl | rfl <;>
    rcases hcases d with rfl | rfl <;>
    rcases hcases e with rfl | rfl <;>
    rcases hcases f with rfl | rfl <;>
    rcases hcases m with rfl | rfl
  all_goals revert t
  all_goals unfold Step Valid Legal Emit W20Spatial.Bind
  all_goals decide +kernel

private theorem sampled_next {α : Type}
    (g : Phase12 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → α)
    (h0 : ∀ b c d e f, g 0 b c d e f=g 0 0 0 0 0 0)
    (B C D E F : TwelveBlock → Fin 2) (i : Time) :
    sampled g B C D E F (tick i)=
      g (nextPhase (phase i)) (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)) := by
  have hi : i.val<240 := i.isLt
  by_cases hlast : (phase i).val=11
  · have hp : phase (tick i)=0 := by
      apply Fin.ext
      dsimp only [phase,W20Spatial.tick] at hlast ⊢
      omega
    have hn : nextPhase (phase i)=0 := by
      apply Fin.ext
      change ((phase i).val+1)%12=0
      omega
    simp only [sampled,hp,hn,h0]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [sampled,hp,hb]

private theorem column_next (B C D E F : TwelveBlock → Fin 2) (i : Time) :
    outerColumn B C D E F (tick i)=
      secondCoefficient (nextPhase (phase i)) (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)) := by
  exact sampled_next secondCoefficient (by intros; rfl) B C D E F i

private theorem row_next (B C D E F : TwelveBlock → Fin 2) (i : Time) :
    outerRow B C D E F (tick i)=
      localRow (nextPhase (phase i)) (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)) := by
  exact sampled_next localRow (by intros; rfl) B C D E F i

private theorem row_as_frame (B C D E F : TwelveBlock → Fin 2) (i : Time) :
    outerRow B C D E F i=
      Rec0Rotation.CompactSpatialTwelveExtension.frame (outerColumn B C D E F i) (capRow (fun _ => 1) B i) := by
  have h4 : (i.val%12)%4=i.val%4 := by omega
  simp only [outerRow,sampled,localRow,outerColumn,capRow,capColumn,
    terminalRow,terminalWidth,phase12,phase,Nat.mod_mod,h4]

/-- The explicit next column, with both original carry interfaces. -/
theorem second_extension_link (B C D E F : TwelveBlock → Fin 2)
    (M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :
    Link (outerProfile B C D E F M) (outerColumn B C D E F)
      (innerProfile B C D E F) := by
  intro i
  change Step i.val (outerProfile B C D E F M i) (outerColumn B C D E F i)
    (outerColumn B C D E F (tick i)) (innerProfile B C D E F i)
  have hf := finite_second_extension (phase i) (B (block i)) (C (block i))
    (D (block i)) (E (block i)) (F (block i)) (M i)
    (hBD (block i)) (hEB (block i)) (h2 i) (h6 i)
  rw [column_next B C D E F i]
  have h4 : (i.val%12)%4=i.val%4 := by omega
  have h2mod : (i.val%12)%2=i.val%2 := by omega
  simpa only [outerProfile,outerColumn,sampled,innerProfile,capProfile,innerLow,
    phase,Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance,h4,h2mod] using hf.1

/-- The SAME rows give an original finite symmetric trace of widths6/5. -/
theorem second_extension_physical (B C D E F : TwelveBlock → Fin 2)
    (M : Time → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val)
    (h2 : ∀ i, (phase i).val=2 →
      (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :
    ∀ i : Time,
      outerRow B C D E F i=
        Rec0Rotation.CompactSpatialTwelveExtension.frame (outerColumn B C D E F i) (capRow (fun _ => 1) B i) ∧
      Valid i.val (outerProfile B C D E F M i) ∧
      compactOK i.val (outerProfile B C D E F M i) (outerRow B C D E F i)=true ∧
      compactStep i.val (outerProfile B C D E F M i) (outerRow B C D E F i)=
        outerRow B C D E F (tick i) ∧
      (outerRow B C D E F i).reverse=outerRow B C D E F i ∧
      (outerRow B C D E F i).length=4+terminalWidth i.val ∧
      (outerRow B C D E F i).all (fun x => decide (x≤18))=true ∧
      ((outerRow B C D E F i).drop 2).take (terminalWidth i.val)=terminalRow i.val := by
  intro i
  have hf := finite_second_extension (phase i) (B (block i)) (C (block i))
    (D (block i)) (E (block i)) (F (block i)) (M i)
    (hBD (block i)) (hEB (block i)) (h2 i) (h6 i)
  have hl := second_extension_link B C D E F M hBD hEB h2 h6 i
  refine ⟨row_as_frame B C D E F i,hl.1,?_⟩
  rw [row_next B C D E F i]
  have h4 : (i.val%12)%4=i.val%4 := by omega
  have h2mod : (i.val%12)%2=i.val%2 := by omega
  simpa only [outerRow,sampled,outerProfile,phase,compactOK,compactStep,
    terminalWidth,terminalRow,phase12,Nat.mod_mod,h4,h2mod] using hf.2

/-- A canonical free-low choice supplies two joined actual Links and the trace. -/
theorem canonical_second_extension (B C D E F : TwelveBlock → Fin 2)
    (hBD : ∀ j, (B j).val≤(D j).val)
    (hEB : ∀ j, (E j).val≤(B j).val) :
    Link (outerProfile B C D E F (canonicalLow B)) (outerColumn B C D E F)
      (innerProfile B C D E F) ∧
    Link (innerProfile B C D E F) (capColumn (fun _ => 1) B)
      (centerProfile (fun _ => 1) B) ∧
    ∀ i : Time,
      Valid i.val (outerProfile B C D E F (canonicalLow B) i) ∧
      compactOK i.val (outerProfile B C D E F (canonicalLow B) i)
        (outerRow B C D E F i)=true ∧
      compactStep i.val (outerProfile B C D E F (canonicalLow B) i)
        (outerRow B C D E F i)=outerRow B C D E F (tick i) := by
  have h2 : ∀ i, (phase i).val=2 →
      (canonicalLow B i).val≤
        4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val := by
    intro i hi
    have hn : (phase i).val≠6 := by omega
    simpa only [canonicalLow,hn,ite_false] using
      (Nat.zero_le (4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val))
  have h6 : ∀ i, (phase i).val=6 →
      (B (block i)).val≤(canonicalLow B i).val := by
    intro i hi
    simpa only [canonicalLow,hi,ite_true] using (Nat.le_refl ((B (block i)).val))
  have hfirst6 : ∀ i, (phase i).val=6 →
      (B (block i)).val≤(innerLow C D E F i).val := by
    intro i hi
    simpa only [innerLow,firstLow,hi] using (hBD (block i))
  have hfirst10 : ∀ i, (phase i).val=10 →
      (innerLow C D E F i).val≤((fun _ : TwelveBlock => (1 : Fin 2))
        (nextBlock (block i))).val := by
    intro i hi
    have hf : (F (block i)).val≤1 := by have h := (F (block i)).isLt; omega
    simpa only [innerLow,firstLow,hi] using hf
  refine ⟨second_extension_link B C D E F (canonicalLow B) hBD hEB h2 h6,
    extension_link (fun _ => 1) B (innerLow C D E F) hfirst6 hfirst10,?_⟩
  intro i
  have h := second_extension_physical B C D E F (canonicalLow B) hBD hEB h2 h6 i
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩

#print axioms second_extension_link
#print axioms second_extension_physical
#print axioms canonical_second_extension
end Rec0Rotation.CompactSpatialTwelveSecondExtension
