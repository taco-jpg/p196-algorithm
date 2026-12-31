import CompactSpatialTwelveThirdExtension

/-! An explicit fourth outward parameter transfer for the same terminal trace.
All four words range over twenty blocks. The two final odd-step alternatives
and the next block's parameters are retained in the original Time240 clock. -/
namespace Rec0Rotation.CompactSpatialTwelveFourthExtension
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def inputBit (k r g : Fin 2) (t : Phase12) : Fin 2 :=
  match t.val with
  | 2 => k
  | 4 => r
  | 8 => g
  | 10 => g
  | _ => 0
def inputLow (K R G : TwelveBlock → Fin 2) : Time → Fin 2 :=
  fun i => inputBit (K (block i)) (R (block i)) (G (block i)) (phase i)

def fourthCoefficient (t : Phase12) (k kn r g jn : Fin 2) : Nat :=
  match t.val with
  | 0 => 9-5*k.val
  | 1 => 3+5*k.val
  | 2 => 7+9*k.val
  | 3 => 12+5*r.val
  | 4 => 6+9*r.val
  | 5 => 11
  | 6 => 4
  | 7 => 12+2*g.val
  | 8 => 6+3*g.val
  | 9 => 12+4*g.val
  | 10 => 5+9*g.val
  | _ => 9+3*kn.val+5*jn.val
def nextCoefficient (t : Phase12) (k kn r g jn : Fin 2) : Nat :=
  if t.val=11 then 9-5*kn.val else fourthCoefficient (nextPhase t) k kn r g jn

def fourthPort (t : Phase12) (k kn r g jn u : Fin 2) : Port :=
  match t.val with
  | 0 => ⟨u.val,1-k.val,9-5*k.val+u.val⟩
  | 1 => ⟨1-k.val,0,0⟩
  | 2 => ⟨u.val,k.val,5+k.val+5*r.val-u.val⟩
  | 3 => ⟨1-r.val,1,0⟩
  | 4 => ⟨u.val,r.val,6-r.val+u.val⟩
  | 5 => ⟨1,1,0⟩
  | 6 => ⟨u.val,0,8+2*g.val-u.val⟩
  | 7 => ⟨1-g.val,1,0⟩
  | 8 => ⟨u.val,0,6+u.val-7*g.val⟩
  | 9 => ⟨g.val,1,0⟩
  | 10 => ⟨u.val,g.val,4+3*kn.val+5*jn.val+g.val-u.val⟩
  | _ => ⟨1-kn.val,kn.val+jn.val,0⟩

def localRow (t : Phase12) (k kn r g jn : Fin 2) : List Nat :=
  Rec0Rotation.CompactSpatialTwelveExtension.frame (fourthCoefficient t k kn r g jn)
    (Rec0Rotation.CompactSpatialTwelveThirdExtension.localRow t 0 1)
def nextRow (t : Phase12) (k kn r g jn : Fin 2) : List Nat :=
  if t.val=11 then localRow 0 kn 0 0 0 0
  else localRow (nextPhase t) k kn r g jn

def fourthColumn (K R G J : TwelveBlock → Fin 2) : Column :=
  fun i => fourthCoefficient (phase i) (K (block i)) (K (nextBlock (block i)))
    (R (block i)) (G (block i)) (J (nextBlock (block i)))
def fourthProfile (K R G J : TwelveBlock → Fin 2) (U : Time → Fin 2) : Profile :=
  fun i => fourthPort (phase i) (K (block i)) (K (nextBlock (block i)))
    (R (block i)) (G (block i)) (J (nextBlock (block i))) (U i)
def targetProfile (K R G : TwelveBlock → Fin 2) : Profile :=
  Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdProfile
    (fun _ => 0) (fun _ => 1) (inputLow K R G)
def fourthRow (K R G J : TwelveBlock → Fin 2) : Time → List Nat :=
  fun i => localRow (phase i) (K (block i)) (K (nextBlock (block i)))
    (R (block i)) (G (block i)) (J (nextBlock (block i)))
def canonicalLow (R G : TwelveBlock → Fin 2) (i : Time) : Fin 2 :=
  match (phase i).val with
  | 2 => R (block i)
  | 6 => G (block i)
  | 8 => G (block i)
  | 10 => G (block i)
  | _ => 0


private theorem finite_fourth_extension :
    ∀ t : Phase12, ∀ k kn r g jn u : Fin 2,
      k.val+r.val≤1 → kn.val+jn.val≤1 →
      (t.val=0 → u.val≤k.val) → (t.val=2 → r.val≤u.val) →
      (t.val=6 → g.val≤u.val) → (t.val=8 → g.val≤u.val) →
      (t.val=10 → jn=1 → g.val≤u.val) →
      Step t.val (fourthPort t k kn r g jn u)
        (fourthCoefficient t k kn r g jn) (nextCoefficient t k kn r g jn)
        (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdPort t 0 0 1 (inputBit k r g t)) ∧
      compactOK t.val (fourthPort t k kn r g jn u) (localRow t k kn r g jn)=true ∧
      compactStep t.val (fourthPort t k kn r g jn u) (localRow t k kn r g jn)=
        nextRow t k kn r g jn ∧
      (localRow t k kn r g jn).reverse=localRow t k kn r g jn ∧
      (localRow t k kn r g jn).length=8+terminalWidth t.val ∧
      (localRow t k kn r g jn).all (fun x => decide (x≤18))=true ∧
      ((localRow t k kn r g jn).drop 4).take (terminalWidth t.val)=terminalRow t.val := by
  have hcases (z : Fin 2) : z=0 ∨ z=1 := by
    have hz : z.val<2 := z.isLt
    have hv : z.val=0 ∨ z.val=1 := by omega
    rcases hv with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  intro t k kn r g jn u
  rcases hcases k with rfl | rfl <;>
    rcases hcases kn with rfl | rfl <;>
    rcases hcases r with rfl | rfl <;>
    rcases hcases g with rfl | rfl <;>
    rcases hcases jn with rfl | rfl <;>
    rcases hcases u with rfl | rfl
  all_goals revert t
  all_goals unfold Step Valid Legal Emit W20Spatial.Bind
  all_goals decide +kernel

private theorem column_next (K R G J : TwelveBlock → Fin 2) (i : Time) :
    fourthColumn K R G J (tick i)=
      nextCoefficient (phase i) (K (block i)) (K (nextBlock (block i)))
        (R (block i)) (G (block i)) (J (nextBlock (block i))) := by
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
    simp only [fourthColumn,hp,hb,nextCoefficient,hlast,ite_true,fourthCoefficient]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [fourthColumn,hp,hb,nextCoefficient,hlast,ite_false]

private theorem row_next (K R G J : TwelveBlock → Fin 2) (i : Time) :
    fourthRow K R G J (tick i)=
      nextRow (phase i) (K (block i)) (K (nextBlock (block i)))
        (R (block i)) (G (block i)) (J (nextBlock (block i))) := by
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
    simp only [fourthRow,hp,hb,nextRow,hlast,ite_true,localRow,
      fourthCoefficient]
  · have hp : phase (tick i)=nextPhase (phase i) := by
      apply Fin.ext
      dsimp only [phase,nextPhase,W20Spatial.tick]
      omega
    have hb : block (tick i)=block i := by
      apply Fin.ext
      dsimp only [block,W20Spatial.tick,phase] at hlast ⊢
      omega
    simp only [fourthRow,hp,hb,nextRow,hlast,ite_false]

private theorem row_as_frame (K R G J : TwelveBlock → Fin 2) (i : Time) :
    fourthRow K R G J i=Rec0Rotation.CompactSpatialTwelveExtension.frame (fourthColumn K R G J i)
      (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdRow (fun _ => 0) (fun _ => 1) i) := by
  rfl


/-- Explicit fourth-column transfer, including both final odd carry alternatives. -/
theorem fourth_extension_link (K R G J : TwelveBlock → Fin 2) (U : Time → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1)
    (h0 : ∀ i, (phase i).val=0 → (U i).val≤(K (block i)).val)
    (h2 : ∀ i, (phase i).val=2 → (R (block i)).val≤(U i).val)
    (h6 : ∀ i, (phase i).val=6 → (G (block i)).val≤(U i).val)
    (h8 : ∀ i, (phase i).val=8 → (G (block i)).val≤(U i).val)
    (h10 : ∀ i, (phase i).val=10 →
      J (nextBlock (block i))=1 → (G (block i)).val≤(U i).val) :
    Link (fourthProfile K R G J U) (fourthColumn K R G J) (targetProfile K R G) := by
  intro i
  change Step i.val (fourthProfile K R G J U i) (fourthColumn K R G J i)
    (fourthColumn K R G J (tick i)) (targetProfile K R G i)
  have hf := finite_fourth_extension (phase i) (K (block i)) (K (nextBlock (block i)))
    (R (block i)) (G (block i)) (J (nextBlock (block i))) (U i)
    (hKR (block i)) (hKJ (nextBlock (block i))) (h0 i) (h2 i) (h6 i) (h8 i) (h10 i)
  rw [column_next K R G J i]
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  simpa only [fourthProfile,fourthColumn,targetProfile,
    Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdProfile,inputLow,
    phase,Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance,hfour,htwo] using hf.1


/-- The same explicit rows give a symmetric original compact trace of widths10/9. -/
theorem fourth_extension_physical (K R G J : TwelveBlock → Fin 2) (U : Time → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1)
    (h0 : ∀ i, (phase i).val=0 → (U i).val≤(K (block i)).val)
    (h2 : ∀ i, (phase i).val=2 → (R (block i)).val≤(U i).val)
    (h6 : ∀ i, (phase i).val=6 → (G (block i)).val≤(U i).val)
    (h8 : ∀ i, (phase i).val=8 → (G (block i)).val≤(U i).val)
    (h10 : ∀ i, (phase i).val=10 →
      J (nextBlock (block i))=1 → (G (block i)).val≤(U i).val) :
    ∀ i : Time,
      fourthRow K R G J i=Rec0Rotation.CompactSpatialTwelveExtension.frame (fourthColumn K R G J i)
        (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdRow (fun _ => 0) (fun _ => 1) i) ∧
      Valid i.val (fourthProfile K R G J U i) ∧
      compactOK i.val (fourthProfile K R G J U i) (fourthRow K R G J i)=true ∧
      compactStep i.val (fourthProfile K R G J U i) (fourthRow K R G J i)=fourthRow K R G J (tick i) ∧
      (fourthRow K R G J i).reverse=fourthRow K R G J i ∧
      (fourthRow K R G J i).length=8+terminalWidth i.val ∧
      (fourthRow K R G J i).all (fun x => decide (x≤18))=true ∧
      ((fourthRow K R G J i).drop 4).take (terminalWidth i.val)=terminalRow i.val := by
  intro i
  have hf := finite_fourth_extension (phase i) (K (block i)) (K (nextBlock (block i)))
    (R (block i)) (G (block i)) (J (nextBlock (block i))) (U i)
    (hKR (block i)) (hKJ (nextBlock (block i))) (h0 i) (h2 i) (h6 i) (h8 i) (h10 i)
  have hl := fourth_extension_link K R G J U hKR hKJ h0 h2 h6 h8 h10 i
  refine ⟨row_as_frame K R G J i,hl.1,?_⟩
  rw [row_next K R G J i]
  have hfour : (i.val%12)%4=i.val%4 := by omega
  have htwo : (i.val%12)%2=i.val%2 := by omega
  simpa only [fourthRow,fourthProfile,phase,compactOK,compactStep,
    terminalWidth,terminalRow,phase12,Nat.mod_mod,hfour,htwo] using hf.2


/-- Canonical free lows give four joined original Links and the SAME finite trace. -/
theorem canonical_fourth_extension (K R G J : TwelveBlock → Fin 2)
    (hKR : ∀ j, (K j).val+(R j).val≤1)
    (hKJ : ∀ j, (K j).val+(J j).val≤1) :
    Link (fourthProfile K R G J (canonicalLow R G)) (fourthColumn K R G J)
      (targetProfile K R G) ∧
    Link (targetProfile K R G)
      (Rec0Rotation.CompactSpatialTwelveThirdExtension.thirdColumn (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveThirdExtension.targetProfile (fun _ => 0) (fun _ => 1)) ∧
    Link (Rec0Rotation.CompactSpatialTwelveThirdExtension.targetProfile (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.outerColumn
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1)) ∧
    Link (Rec0Rotation.CompactSpatialTwelveSecondExtension.innerProfile
        (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1))
      (capColumn (fun _ => 1) (fun _ => 0)) (centerProfile (fun _ => 1) (fun _ => 0)) ∧
    ∀ i : Time,
      Valid i.val (fourthProfile K R G J (canonicalLow R G) i) ∧
      compactOK i.val (fourthProfile K R G J (canonicalLow R G) i)
        (fourthRow K R G J i)=true ∧
      compactStep i.val (fourthProfile K R G J (canonicalLow R G) i)
        (fourthRow K R G J i)=fourthRow K R G J (tick i) := by
  have h0 : ∀ i, (phase i).val=0 →
      (canonicalLow R G i).val≤(K (block i)).val := by
    intro i hi
    simpa only [canonicalLow,hi] using (Nat.zero_le ((K (block i)).val))
  have h2 : ∀ i, (phase i).val=2 →
      (R (block i)).val≤(canonicalLow R G i).val := by
    intro i hi
    simpa only [canonicalLow,hi] using (Nat.le_refl ((R (block i)).val))
  have h6 : ∀ i, (phase i).val=6 →
      (G (block i)).val≤(canonicalLow R G i).val := by
    intro i hi
    simpa only [canonicalLow,hi] using (Nat.le_refl ((G (block i)).val))
  have h8 : ∀ i, (phase i).val=8 →
      (G (block i)).val≤(canonicalLow R G i).val := by
    intro i hi
    simpa only [canonicalLow,hi] using (Nat.le_refl ((G (block i)).val))
  have h10 : ∀ i, (phase i).val=10 → J (nextBlock (block i))=1 →
      (G (block i)).val≤(canonicalLow R G i).val := by
    intro i hi hj
    simpa only [canonicalLow,hi] using (Nat.le_refl ((G (block i)).val))
  have h01 : (0 : Fin 2)≠1 := by decide +kernel
  have ht4 : ∀ i, (phase i).val=4 →
      (fun _ : TwelveBlock => (0 : Fin 2)) (block i)=1 →
      (fun _ : TwelveBlock => (1 : Fin 2)) (block i)=0 →
      inputLow K R G i=0 := by
    intro i hi hb hf
    exact (h01 hb).elim
  have ht6 : ∀ i, (phase i).val=6 →
      (fun _ : TwelveBlock => (0 : Fin 2)) (block i)=1 →
      (fun _ : TwelveBlock => (1 : Fin 2)) (block i)=1 →
      inputLow K R G i=1 := by
    intro i hi hb hf
    exact (h01 hb).elim
  have ht := Rec0Rotation.CompactSpatialTwelveThirdExtension.third_extension_link
    (fun _ => 0) (fun _ => 1) (inputLow K R G) ht4 ht6
  have hc := Rec0Rotation.CompactSpatialTwelveThirdExtension.canonical_third_extension
    (fun _ => 0) (fun _ => 1)
  refine ⟨fourth_extension_link K R G J (canonicalLow R G)
    hKR hKJ h0 h2 h6 h8 h10,ht,hc.2.1,hc.2.2.1,?_⟩
  intro i
  have hp := fourth_extension_physical K R G J (canonicalLow R G)
    hKR hKJ h0 h2 h6 h8 h10 i
  exact ⟨hp.2.1,hp.2.2.1,hp.2.2.2.1⟩

#print axioms fourth_extension_link
#print axioms fourth_extension_physical
#print axioms canonical_fourth_extension
end Rec0Rotation.CompactSpatialTwelveFourthExtension
