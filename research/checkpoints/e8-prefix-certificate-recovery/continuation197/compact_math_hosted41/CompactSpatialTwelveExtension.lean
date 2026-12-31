import CompactSpatialTwelvePorts

/-! An explicit original-operator extension of the full terminal-port family.
Two arbitrary binary words select the twelve-phase blocks. The SAME actual
column pads the terminal rows to widths4/3; no outer donor cap is supplied. -/
namespace Rec0Rotation.CompactSpatialTwelveExtension
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev TwelveBlock := Fin 20
def block (i : Time) : TwelveBlock := ⟨i.val/12,by have h:=i.isLt; omega⟩
def nextBlock (j : TwelveBlock) : TwelveBlock := ⟨(j.val+1)%20,by omega⟩
def phase (i : Time) : Phase12 := ⟨i.val%12,by omega⟩

def coefficient (a an b : Fin 2) (t : Phase12) : Nat :=
  match t.val with
  | 0 => 3+9*a.val
  | 1 => 7
  | 2 => 14
  | 3 => 8
  | 4 => 17
  | 5 => 13
  | 6 => 8
  | 7 => 13+5*b.val
  | 8 => 8+9*b.val
  | 9 => 10
  | 10 => 1
  | _ => 1+5*an.val

def nextCoefficient (a an b : Fin 2) (t : Phase12) : Nat :=
  if t.val=11 then 3+9*an.val else coefficient a an b (nextPhase t)

def terminalBit (a b : Fin 2) (t : Phase12) : Fin 2 :=
  match t.val with
  | 0 => a
  | 2 => 1
  | 4 => 1
  | 8 => b
  | _ => 0

def sourcePort (a an b l : Fin 2) (t : Phase12) : Port :=
  match t.val with
  | 0 => ⟨l.val,a.val,3-a.val+l.val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨l.val,1,4-l.val⟩
  | 3 => ⟨0,0,0⟩
  | 4 => ⟨l.val,1,7+l.val⟩
  | 5 => ⟨1,1,0⟩
  | 6 => ⟨l.val,0,5+5*b.val-l.val⟩
  | 7 => ⟨1-b.val,1,0⟩
  | 8 => ⟨l.val,b.val,8-b.val+l.val⟩
  | 9 => ⟨1,1,0⟩
  | 10 => ⟨l.val,0,5*an.val-l.val⟩
  | _ => ⟨1-an.val,0,0⟩

def frame (x : Nat) (C : List Nat) : List Nat := [x]++C++[x]

def capColumn (A B : TwelveBlock → Fin 2) : Column :=
  fun i => coefficient (A (block i)) (A (nextBlock (block i)))
    (B (block i)) (phase i)
def capProfile (A B : TwelveBlock → Fin 2) (L : Time → Fin 2) : Profile :=
  fun i => sourcePort (A (block i)) (A (nextBlock (block i)))
    (B (block i)) (L i) (phase i)
def centerProfile (A B : TwelveBlock → Fin 2) : Profile :=
  fun i => portFamily i.val (terminalBit (A (block i)) (B (block i)) (phase i))
def capRow (A B : TwelveBlock → Fin 2) (i : Time) : List Nat :=
  frame (capColumn A B i) (terminalRow i.val)
def canonicalLow (B : TwelveBlock → Fin 2) (i : Time) : Fin 2 :=
  if (phase i).val=6 then B (block i) else 0

private theorem finite_extension :
    ∀ t : Phase12, ∀ a an b l : Fin 2,
      (t.val=6 → b.val≤l.val) → (t.val=10 → l.val≤an.val) →
      Step t.val (sourcePort a an b l t) (coefficient a an b t)
        (nextCoefficient a an b t) (portFamily t.val (terminalBit a b t)) ∧
      compactOK t.val (sourcePort a an b l t)
        (frame (coefficient a an b t) (terminalRow t.val))=true ∧
      compactStep t.val (sourcePort a an b l t)
        (frame (coefficient a an b t) (terminalRow t.val))=
        frame (nextCoefficient a an b t) (terminalRow (t.val+1)) ∧
      (frame (coefficient a an b t) (terminalRow t.val)).reverse=
        frame (coefficient a an b t) (terminalRow t.val) ∧
      (frame (coefficient a an b t) (terminalRow t.val)).length=
        2+terminalWidth t.val ∧
      (frame (coefficient a an b t) (terminalRow t.val)).all
        (fun x => decide (x≤18))=true ∧
      ((frame (coefficient a an b t) (terminalRow t.val)).drop 1).take
        (terminalWidth t.val)=terminalRow t.val := by
  unfold Step Valid Legal Emit W20Spatial.Bind
  decide +kernel

private theorem column_next (A B : TwelveBlock → Fin 2) (i : Time) :
    capColumn A B (tick i)=
      nextCoefficient (A (block i)) (A (nextBlock (block i)))
        (B (block i)) (phase i) := by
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
    simp only [capColumn,hb,hp,nextCoefficient,hlast,ite_true,coefficient]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [capColumn,hb,hp,nextCoefficient,hlast,ite_false]

private theorem terminal_after_phase (i : Time) :
    terminalRow ((phase i).val+1)=terminalRow (tick i).val := by
  have h4 : (i.val%12+1)%4=((i.val+1)%240)%4 := by omega
  have h12 : (i.val%12+1)%12=((i.val+1)%240)%12 := by omega
  simp only [terminalRow,terminalWidth,phase12,phase,W20Spatial.tick,h4,h12]

/-- A concrete incoming column with arbitrary block words and stated low carries. -/
theorem extension_link (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(L i).val)
    (h10 : ∀ i, (phase i).val=10 →
      (L i).val≤(A (nextBlock (block i))).val) :
    Link (capProfile A B L) (capColumn A B) (centerProfile A B) := by
  intro i
  change Step i.val (capProfile A B L i) (capColumn A B i)
    (capColumn A B (tick i)) (centerProfile A B i)
  have hf := finite_extension (phase i) (A (block i))
    (A (nextBlock (block i))) (B (block i)) (L i) (h6 i) (h10 i)
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  rw [column_next A B i]
  simpa only [capProfile,capColumn,centerProfile,phase,portFamily,Nat.mod_mod,
    Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance,hfour,htwo] using hf.1

/-- The SAME column gives a finite symmetric original compact trace of widths4/3. -/
theorem extension_physical (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    (h6 : ∀ i, (phase i).val=6 → (B (block i)).val≤(L i).val)
    (h10 : ∀ i, (phase i).val=10 →
      (L i).val≤(A (nextBlock (block i))).val) :
    ∀ i : Time,
      Valid i.val (capProfile A B L i) ∧
      compactOK i.val (capProfile A B L i) (capRow A B i)=true ∧
      compactStep i.val (capProfile A B L i) (capRow A B i)=capRow A B (tick i) ∧
      (capRow A B i).reverse=capRow A B i ∧
      (capRow A B i).length=2+terminalWidth i.val ∧
      (capRow A B i).all (fun x => decide (x≤18))=true ∧
      ((capRow A B i).drop 1).take (terminalWidth i.val)=terminalRow i.val := by
  intro i
  have hf := finite_extension (phase i) (A (block i))
    (A (nextBlock (block i))) (B (block i)) (L i) (h6 i) (h10 i)
  have hl := extension_link A B L h6 h10 i
  refine ⟨hl.1,?_⟩
  have hn : capRow A B (tick i)=
      frame (nextCoefficient (A (block i)) (A (nextBlock (block i)))
        (B (block i)) (phase i)) (terminalRow ((phase i).val+1)) := by
    rw [capRow,column_next A B i,← terminal_after_phase i]
  rw [hn]
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  simpa only [capRow,capProfile,capColumn,phase,compactOK,compactStep,
    terminalRow,terminalWidth,phase12,Nat.mod_mod,hfour,htwo] using hf.2

/-- Every two-word choice has an explicit legal source profile and physical trace. -/
theorem canonical_extension (A B : TwelveBlock → Fin 2) :
    Link (capProfile A B (canonicalLow B)) (capColumn A B) (centerProfile A B) ∧
    ∀ i : Time,
      Valid i.val (capProfile A B (canonicalLow B) i) ∧
      compactOK i.val (capProfile A B (canonicalLow B) i) (capRow A B i)=true ∧
      compactStep i.val (capProfile A B (canonicalLow B) i) (capRow A B i)=
        capRow A B (tick i) := by
  have h6 : ∀ i, (phase i).val=6 →
      (B (block i)).val≤(canonicalLow B i).val := by
    intro i hi
    simpa only [canonicalLow,hi,ite_true] using
      (Nat.le_refl ((B (block i)).val))
  have h10 : ∀ i, (phase i).val=10 →
      (canonicalLow B i).val≤(A (nextBlock (block i))).val := by
    intro i hi
    have hn : (phase i).val≠6 := by omega
    simpa only [canonicalLow,hn,ite_false] using
      (Nat.zero_le ((A (nextBlock (block i))).val))
  refine ⟨extension_link A B (canonicalLow B) h6 h10,?_⟩
  intro i
  have h := extension_physical A B (canonicalLow B) h6 h10 i
  exact ⟨h.1,h.2.1,h.2.2.1⟩

#print axioms extension_link
#print axioms extension_physical
#print axioms canonical_extension
end Rec0Rotation.CompactSpatialTwelveExtension
