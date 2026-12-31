import CompactSpatialTwelveSecondExtension

/-! A third concrete column around the same twelve-phase terminal rows.
The two block words need not repeat every12 or80. Both original carry
interfaces and the239-to-zero boundary remain explicit. -/
namespace Rec0Rotation.CompactSpatialTwelveThirdExtension
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def middleBit (b : Fin 2) (t : Phase12) : Fin 2 :=
  match t.val with
  | 0 => 1
  | 2 => 1
  | 6 => b
  | 10 => 1
  | _ => 0

def middleLow (B : TwelveBlock → Fin 2) : Time → Fin 2 :=
  fun i => middleBit (B (block i)) (phase i)

def thirdCoefficient (t : Phase12) (b f : Fin 2) : Nat :=
  match t.val with
  | 0 => 13-b.val
  | 1 => 7-b.val
  | 2 => 14-b.val
  | 3 => 12-3*b.val+b.val*f.val
  | 4 => (1-b.val)*(4+f.val)+9*b.val*(1-f.val)
  | 5 => 12-7*b.val+f.val
  | 6 => 6+5*b.val+2*f.val
  | 7 => 9+b.val+3*f.val
  | 8 => 6*f.val
  | 9 => 4+10*f.val
  | 10 => 10
  | _ => 6

def nextCoefficient (t : Phase12) (b bn f : Fin 2) : Nat :=
  if t.val=11 then 13-bn.val else thirdCoefficient (nextPhase t) b f

def thirdPort (t : Phase12) (b bn f n : Fin 2) : Port :=
  match t.val with
  | 0 => ⟨n.val,1,3-b.val+n.val⟩
  | 1 => ⟨b.val,0,0⟩
  | 2 => ⟨n.val,1,8-2*b.val+b.val*f.val-n.val⟩
  | 3 => ⟨b.val+f.val-2*b.val*f.val,1-b.val*(1-f.val),0⟩
  | 4 => ⟨n.val,b.val*(1-f.val),(1-b.val)*(4+f.val)+9*b.val*(1-f.val)+n.val⟩
  | 5 => ⟨1-b.val,1-b.val,0⟩
  | 6 => ⟨n.val,b.val,3+6*b.val+f.val-n.val⟩
  | 7 => ⟨1-b.val,1,0⟩
  | 8 => ⟨n.val,0,6*f.val+n.val⟩
  | 9 => ⟨1,f.val,0⟩
  | 10 => ⟨n.val,1,6-n.val⟩
  | _ => ⟨1-bn.val,0,0⟩

def localRow (t : Phase12) (b f : Fin 2) : List Nat :=
  Rec0Rotation.CompactSpatialTwelveExtension.frame (thirdCoefficient t b f) (Rec0Rotation.CompactSpatialTwelveSecondExtension.localRow t b 1 1 0 f)
def nextRow (t : Phase12) (b bn f : Fin 2) : List Nat :=
  if t.val=11 then localRow 0 bn 0 else localRow (nextPhase t) b f

def thirdColumn (B F : TwelveBlock → Fin 2) : Column :=
  fun i => thirdCoefficient (phase i) (B (block i)) (F (block i))
def thirdProfile (B F : TwelveBlock → Fin 2) (N : Time → Fin 2) : Profile :=
  fun i => thirdPort (phase i) (B (block i)) (B (nextBlock (block i)))
    (F (block i)) (N i)
def targetProfile (B F : TwelveBlock → Fin 2) : Profile :=
  Rec0Rotation.CompactSpatialTwelveSecondExtension.outerProfile B (fun _ => 1) (fun _ => 1) (fun _ => 0) F (middleLow B)
def thirdRow (B F : TwelveBlock → Fin 2) : Time → List Nat :=
  fun i => localRow (phase i) (B (block i)) (F (block i))
def canonicalLow (B F : TwelveBlock → Fin 2) (i : Time) : Fin 2 :=
  if (phase i).val=6 then
    if B (block i)=1 ∧ F (block i)=1 then 1 else 0
  else 0

private theorem finite_third_extension :
    ∀ t : Phase12, ∀ b bn f n : Fin 2,
      (t.val=4 → b=1 → f=0 → n=0) →
      (t.val=6 → b=1 → f=1 → n=1) →
      Step t.val (thirdPort t b bn f n)
        (thirdCoefficient t b f) (nextCoefficient t b bn f)
        (Rec0Rotation.CompactSpatialTwelveSecondExtension.secondPort t b 1 1 0 f (middleBit b t)) ∧
      compactOK t.val (thirdPort t b bn f n) (localRow t b f)=true ∧
      compactStep t.val (thirdPort t b bn f n) (localRow t b f)=nextRow t b bn f ∧
      (localRow t b f).reverse=localRow t b f ∧
      (localRow t b f).length=6+terminalWidth t.val ∧
      (localRow t b f).all (fun x => decide (x≤18))=true ∧
      ((localRow t b f).drop 3).take (terminalWidth t.val)=terminalRow t.val := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem column_next (B F : TwelveBlock → Fin 2) (i : Time) :
    thirdColumn B F (tick i)=
      nextCoefficient (phase i) (B (block i)) (B (nextBlock (block i))) (F (block i)) := by
  have hi : i.val<240 := i.isLt
  by_cases hlast : (phase i).val=11
  · have hp : phase (tick i)=0 := by
      apply Fin.ext
      dsimp only [phase,W20Spatial.tick] at hlast ⊢
      omega
    have hb : block (tick i)=nextBlock (block i) := by
      apply Fin.ext
      dsimp only [block,nextBlock,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [thirdColumn,hp,hb,nextCoefficient,hlast,ite_true,thirdCoefficient]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [thirdColumn,hp,hb,nextCoefficient,hlast,ite_false]

private theorem row_next (B F : TwelveBlock → Fin 2) (i : Time) :
    thirdRow B F (tick i)=
      nextRow (phase i) (B (block i)) (B (nextBlock (block i))) (F (block i)) := by
  have hi : i.val<240 := i.isLt
  by_cases hlast : (phase i).val=11
  · have hp : phase (tick i)=0 := by
      apply Fin.ext
      dsimp only [phase,W20Spatial.tick] at hlast ⊢
      omega
    have hb : block (tick i)=nextBlock (block i) := by
      apply Fin.ext
      dsimp only [block,nextBlock,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [thirdRow,hp,hb,nextRow,hlast,ite_true,localRow,
      thirdCoefficient,Rec0Rotation.CompactSpatialTwelveSecondExtension.localRow,Rec0Rotation.CompactSpatialTwelveSecondExtension.secondCoefficient,coefficient]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [thirdRow,hp,hb,nextRow,hlast,ite_false]

private theorem row_as_frame (B F : TwelveBlock → Fin 2) (i : Time) :
    thirdRow B F i=Rec0Rotation.CompactSpatialTwelveExtension.frame (thirdColumn B F i)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerRow B (fun _ => 1) (fun _ => 1) (fun _ => 0) F i) := by
  rfl

/-- A further actual column, retaining the next block's bit at phase11. -/
theorem third_extension_link (B F : TwelveBlock → Fin 2) (N : Time → Fin 2)
    (h4 : ∀ i, (phase i).val=4 → B (block i)=1 → F (block i)=0 → N i=0)
    (h6 : ∀ i, (phase i).val=6 → B (block i)=1 → F (block i)=1 → N i=1) :
    Link (thirdProfile B F N) (thirdColumn B F) (targetProfile B F) := by
  intro i
  change Step i.val (thirdProfile B F N i) (thirdColumn B F i)
    (thirdColumn B F (tick i)) (targetProfile B F i)
  have hf := finite_third_extension (phase i) (B (block i))
    (B (nextBlock (block i))) (F (block i)) (N i) (h4 i) (h6 i)
  rw [column_next B F i]
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  simpa only [thirdProfile,thirdColumn,targetProfile,Rec0Rotation.CompactSpatialTwelveSecondExtension.outerProfile,middleLow,
    phase,Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance,hfour,htwo] using hf.1

/-- The explicit symmetric widths8/7 trace under its actual source profile. -/
theorem third_extension_physical (B F : TwelveBlock → Fin 2) (N : Time → Fin 2)
    (h4 : ∀ i, (phase i).val=4 → B (block i)=1 → F (block i)=0 → N i=0)
    (h6 : ∀ i, (phase i).val=6 → B (block i)=1 → F (block i)=1 → N i=1) :
    ∀ i : Time,
      thirdRow B F i=Rec0Rotation.CompactSpatialTwelveExtension.frame (thirdColumn B F i)
        (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerRow B (fun _ => 1) (fun _ => 1) (fun _ => 0) F i) ∧
      Valid i.val (thirdProfile B F N i) ∧
      compactOK i.val (thirdProfile B F N i) (thirdRow B F i)=true ∧
      compactStep i.val (thirdProfile B F N i) (thirdRow B F i)=thirdRow B F (tick i) ∧
      (thirdRow B F i).reverse=thirdRow B F i ∧
      (thirdRow B F i).length=6+terminalWidth i.val ∧
      (thirdRow B F i).all (fun x => decide (x≤18))=true ∧
      ((thirdRow B F i).drop 3).take (terminalWidth i.val)=terminalRow i.val := by
  intro i
  have hf := finite_third_extension (phase i) (B (block i))
    (B (nextBlock (block i))) (F (block i)) (N i) (h4 i) (h6 i)
  have hl := third_extension_link B F N h4 h6 i
  refine ⟨row_as_frame B F i,hl.1,?_⟩
  rw [row_next B F i]
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  simpa only [thirdRow,thirdProfile,phase,compactOK,compactStep,
    terminalWidth,terminalRow,phase12,Nat.mod_mod,hfour,htwo] using hf.2

/-- Every pair of block words has this explicit three-column inner construction. -/
theorem canonical_third_extension (B F : TwelveBlock → Fin 2) :
    Link (thirdProfile B F (canonicalLow B F)) (thirdColumn B F) (targetProfile B F) ∧
    Link (targetProfile B F)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn B (fun _ => 1) (fun _ => 1) (fun _ => 0) F)
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B (fun _ => 1) (fun _ => 1) (fun _ => 0) F) ∧
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile B (fun _ => 1) (fun _ => 1) (fun _ => 0) F)
      (capColumn (fun _ => 1) B) (centerProfile (fun _ => 1) B) ∧
    ∀ i : Time,
      Valid i.val (thirdProfile B F (canonicalLow B F) i) ∧
      compactOK i.val (thirdProfile B F (canonicalLow B F) i) (thirdRow B F i)=true ∧
      compactStep i.val (thirdProfile B F (canonicalLow B F) i) (thirdRow B F i)=
        thirdRow B F (tick i) := by
  have h4 : ∀ i, (phase i).val=4 →
      B (block i)=1 → F (block i)=0 → canonicalLow B F i=0 := by
    intro i hi hb hf
    have hn : (phase i).val≠6 := by omega
    simp only [canonicalLow,hn,ite_false]
  have h6 : ∀ i, (phase i).val=6 →
      B (block i)=1 → F (block i)=1 → canonicalLow B F i=1 := by
    intro i hi hb hf
    rw [canonicalLow,if_pos hi,if_pos ⟨hb,hf⟩]
  have hBD : ∀ j, (B j).val≤((1 : Fin 2)).val := by
    intro j
    have hj := (B j).isLt
    change (B j).val≤1
    omega
  have hEB : ∀ j, ((0 : Fin 2)).val≤(B j).val := by
    intro j
    exact Nat.zero_le _
  have hmid2 : ∀ i, (phase i).val=2 →
      (middleLow B i).val≤4*((1 : Fin 2)).val+2*((1 : Fin 2)).val-(B (block i)).val := by
    intro i hi
    have hm : middleLow B i=1 := by simp only [middleLow,middleBit,hi]
    rw [hm]
    have hb := hBD (block i)
    change 1≤6-(B (block i)).val
    omega
  have hmid6 : ∀ i, (phase i).val=6 →
      (B (block i)).val≤(middleLow B i).val := by
    intro i hi
    simpa only [middleLow,middleBit,hi] using (Nat.le_refl ((B (block i)).val))
  have hchain := Rec0Rotation.CompactSpatialTwelveSecondExtension.canonical_second_extension B (fun _ => 1) (fun _ => 1)
    (fun _ => 0) F hBD hEB
  refine ⟨third_extension_link B F (canonicalLow B F) h4 h6,
    Rec0Rotation.CompactSpatialTwelveSecondExtension.second_extension_link B (fun _ => 1) (fun _ => 1) (fun _ => 0) F
      (middleLow B) hBD hEB hmid2 hmid6,hchain.2.1,?_⟩
  intro i
  have hp := third_extension_physical B F (canonicalLow B F) h4 h6 i
  exact ⟨hp.2.1,hp.2.2.1,hp.2.2.2.1⟩

#print axioms third_extension_link
#print axioms third_extension_physical
#print axioms canonical_third_extension
end Rec0Rotation.CompactSpatialTwelveThirdExtension
