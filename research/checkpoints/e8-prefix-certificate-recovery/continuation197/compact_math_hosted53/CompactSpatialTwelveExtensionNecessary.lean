import CompactSpatialTwelveExtension
import CompactRootPredecessor
import Lean.PrivateName

/-! Necessary first-column data for an arbitrary original terminal-port word.
All120 even-time bits enter unrestricted. The SAME incoming Link forces four
even bits per twelve-time block and its actual column. No exterior cap or
whole compact return is asserted. -/
namespace Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def atTime (j : TwelveBlock) (r : Phase12) : Time :=
  ⟨12*j.val+r.val,by have hj:=j.isLt; have hr:=r.isLt; omega⟩
def firstWord (E : Time → Fin 2) (j : TwelveBlock) : Fin 2 :=
  E (atTime j 0)
def ninthWord (E : Time → Fin 2) (j : TwelveBlock) : Fin 2 :=
  E (atTime j 8)
def fullCenterProfile (E : Time → Fin 2) : Profile :=
  fun i => portFamily i.val (E i)

open Lean in
macro "twelveNecessaryOriginalPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase)

private theorem bit_values (e : Fin 2) : e.val=0 ∨ e.val=1 := by
  have he:=e.isLt
  omega

private theorem index_phase (j : TwelveBlock) (r : Phase12) :
    (atTime j r).val%12=r.val := by
  have hr:=r.isLt
  dsimp only [atTime]
  omega

private theorem index_decompose (i : Time) :
    atTime (block i) (phase i)=i := by
  apply Fin.ext
  dsimp only [atTime,block,phase]
  omega

private theorem index_tick (j : TwelveBlock) (r : Phase12) :
    tick (atTime j r)=
      if r.val=11 then atTime (nextBlock j) 0 else atTime j (nextPhase r) := by
  apply Fin.ext
  have hj:=j.isLt
  have hr:=r.isLt
  by_cases h : r.val=11
  · simp only [h,ite_true]
    dsimp only [W20Spatial.tick,atTime,nextBlock]
    omega
  · simp only [h,ite_false]
    dsimp only [W20Spatial.tick,atTime,nextPhase]
    omega

private theorem step_at {E : Time → Fin 2} {p : Profile} {x : Column}
    (h : Link p x (fullCenterProfile E)) (j : TwelveBlock) (r : Phase12) :
    Step r.val (p (atTime j r)) (x (atTime j r))
      (x (if r.val=11 then atTime (nextBlock j) 0 else atTime j (nextPhase r)))
      (portFamily r.val (E (atTime j r))) := by
  have hs : Step (atTime j r).val (p (atTime j r)) (x (atTime j r))
      (x (tick (atTime j r)))
      (portFamily (atTime j r).val (E (atTime j r))) := h (atTime j r)
  have h4 : (atTime j r).val%4=r.val%4 := by
    dsimp only [atTime]
    omega
  have h12 := index_phase j r
  have ht := (twelveNecessaryOriginalPhase (atTime j r).val
    (p (atTime j r)) (portFamily (atTime j r).val (E (atTime j r)))
    (x (atTime j r)) (x (tick (atTime j r)))).mp hs
  have hr : Step (r.val%4) (p (atTime j r)) (x (atTime j r))
      (x (tick (atTime j r))) (portFamily r.val (E (atTime j r))) := by
    simpa only [h4,portFamily,h12,Nat.mod_eq_of_lt r.isLt] using ht
  have hf := (twelveNecessaryOriginalPhase r.val
    (p (atTime j r)) (portFamily r.val (E (atTime j r)))
    (x (atTime j r)) (x (tick (atTime j r)))).mpr hr
  simpa only [index_tick] using hf

private theorem anchor_two (e : Fin 2) (p : Port) (x y : Nat)
    (h : Step 2 p x y (portFamily 2 e)) : x=5+9*e.val := by
  rcases bit_values e with he | he <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,he] at h ⊢ <;> omega

private theorem anchor_six (e : Fin 2) (p : Port) (x y : Nat)
    (h : Step 6 p x y (portFamily 6 e)) : x=8+9*e.val := by
  rcases bit_values e with he | he <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,he] at h ⊢ <;> omega

private theorem anchor_ten (e : Fin 2) (p : Port) (x y : Nat)
    (h : Step 10 p x y (portFamily 10 e)) : x=1+9*e.val := by
  rcases bit_values e with he | he <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,he] at h ⊢ <;> omega

private theorem first_chunk (a e : Fin 2)
    (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 (portFamily 0 a))
    (h1 : Step 1 p1 x1 x2 (portFamily 1 0))
    (h2 : Step 2 p2 x2 x3 (portFamily 2 e)) :
    e.val=1 ∧ x0=3+9*a.val ∧ x1=7 ∧ x2=14 := by
  have hx2 := anchor_two e p2 x2 x3 h2
  clear h2
  rcases bit_values a with ha | ha <;>
    rcases bit_values e with he | he <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,ha,he] at h0 h1 hx2 ⊢ <;> omega

private theorem middle_chunk (a e : Fin 2)
    (p4 p5 p6 : Port) (x4 x5 x6 x7 : Nat)
    (h4 : Step 4 p4 x4 x5 (portFamily 4 a))
    (h5 : Step 5 p5 x5 x6 (portFamily 5 0))
    (h6 : Step 6 p6 x6 x7 (portFamily 6 e)) :
    e.val=0 ∧ x4=8+9*a.val ∧ x5=13 ∧ x6=8 := by
  have hx6 := anchor_six e p6 x6 x7 h6
  clear h6
  rcases bit_values a with ha | ha <;>
    rcases bit_values e with he | he <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,ha,he] at h4 h5 hx6 ⊢ <;> omega

private theorem middle_join (e a : Fin 2)
    (p2 p3 : Port) (x2 x3 x4 : Nat)
    (he : e.val=1) (hx2 : x2=14) (hx4 : x4=8+9*a.val)
    (h2 : Step 2 p2 x2 x3 (portFamily 2 e))
    (h3 : Step 3 p3 x3 x4 (portFamily 3 0)) :
    a.val=1 ∧ x3=8 := by
  have hhi : p3.hi=0 ∨ p3.hi=1 := by
    have hb : p3.hi≤1 := h3.1.2.1
    omega
  rcases bit_values a with ha | ha <;>
    rcases hhi with hh | hh <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,he,hx2,hx4,ha,hh] at h2 h3 ⊢ <;> omega

private theorem last_chunk (b e : Fin 2)
    (p8 p9 p10 : Port) (x8 x9 x10 x11 : Nat)
    (h8 : Step 8 p8 x8 x9 (portFamily 8 b))
    (h9 : Step 9 p9 x9 x10 (portFamily 9 0))
    (h10 : Step 10 p10 x10 x11 (portFamily 10 e)) :
    e.val=0 ∧ x8=8+9*b.val ∧ x9=10 ∧ x10=1 := by
  have hx10 := anchor_ten e p10 x10 x11 h10
  clear h10
  have hhi : p9.hi=0 ∨ p9.hi=1 := by
    have hb : p9.hi≤1 := h9.1.2.1
    omega
  rcases bit_values b with hb | hb <;>
    rcases bit_values e with he | he <;>
    rcases hhi with hh | hh <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,hb,he,hh] at h8 h9 hx10 ⊢ <;> omega

private theorem seventh_value (b : Fin 2) (p : Port) (x y : Nat)
    (hy : y=8+9*b.val) (h : Step 7 p x y (portFamily 7 0)) :
    x=13+5*b.val := by
  rcases bit_values b with hb | hb <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,hy,hb] at h ⊢ <;> omega

private theorem eleventh_value (an : Fin 2) (p : Port) (x y : Nat)
    (hy : y=3+9*an.val) (h : Step 11 p x y (portFamily 11 0)) :
    x=1+5*an.val := by
  rcases bit_values an with ha | ha <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,portFamily,hy,ha] at h ⊢ <;> omega

private theorem block_forced {E : Time → Fin 2} {p : Profile} {x : Column}
    (h : Link p x (fullCenterProfile E)) (j : TwelveBlock) :
    (E (atTime j 2)).val=1 ∧ (E (atTime j 4)).val=1 ∧
    (E (atTime j 6)).val=0 ∧ (E (atTime j 10)).val=0 ∧
    ∀ r : Phase12, x (atTime j r)=
      coefficient (firstWord E j) (firstWord E (nextBlock j)) (ninthWord E j) r := by
  have hs := first_chunk (E (atTime j 0)) (E (atTime j 2))
    (p (atTime j 0)) (p (atTime j 1)) (p (atTime j 2))
    (x (atTime j 0)) (x (atTime j 1)) (x (atTime j 2)) (x (atTime j 3))
    (step_at h j 0) (step_at h j 1) (step_at h j 2)
  have hm := middle_chunk (E (atTime j 4)) (E (atTime j 6))
    (p (atTime j 4)) (p (atTime j 5)) (p (atTime j 6))
    (x (atTime j 4)) (x (atTime j 5)) (x (atTime j 6)) (x (atTime j 7))
    (step_at h j 4) (step_at h j 5) (step_at h j 6)
  have hj := middle_join (E (atTime j 2)) (E (atTime j 4))
    (p (atTime j 2)) (p (atTime j 3))
    (x (atTime j 2)) (x (atTime j 3)) (x (atTime j 4))
    hs.1 hs.2.2.2 hm.2.1 (step_at h j 2) (step_at h j 3)
  have he := last_chunk (E (atTime j 8)) (E (atTime j 10))
    (p (atTime j 8)) (p (atTime j 9)) (p (atTime j 10))
    (x (atTime j 8)) (x (atTime j 9)) (x (atTime j 10)) (x (atTime j 11))
    (step_at h j 8) (step_at h j 9) (step_at h j 10)
  have hx4 : x (atTime j 4)=17 := by
    simpa only [hj.1] using hm.2.1
  have hx7 := seventh_value (E (atTime j 8)) (p (atTime j 7))
    (x (atTime j 7)) (x (atTime j 8)) he.2.1 (step_at h j 7)
  have hn := first_chunk (E (atTime (nextBlock j) 0)) (E (atTime (nextBlock j) 2))
    (p (atTime (nextBlock j) 0)) (p (atTime (nextBlock j) 1))
    (p (atTime (nextBlock j) 2))
    (x (atTime (nextBlock j) 0)) (x (atTime (nextBlock j) 1))
    (x (atTime (nextBlock j) 2)) (x (atTime (nextBlock j) 3))
    (step_at h (nextBlock j) 0) (step_at h (nextBlock j) 1)
    (step_at h (nextBlock j) 2)
  have hx11 := eleventh_value (E (atTime (nextBlock j) 0)) (p (atTime j 11))
    (x (atTime j 11)) (x (atTime (nextBlock j) 0)) hn.2.1 (step_at h j 11)
  refine ⟨hs.1,hj.1,hm.1,he.1,?_⟩
  rintro ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
      r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2
  · exact hj.2
  · exact hx4
  · exact hm.2.2.1
  · exact hm.2.2.2
  · exact hx7
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2
  · exact hx11

/-- Every actual incoming column forces four of the six even bits per block.
The input word has no period12 or period80 hypothesis. -/
theorem incoming_bit_projection (E : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (fullCenterProfile E)) :
    ∀ j : TwelveBlock,
      (E (atTime j 2)).val=1 ∧ (E (atTime j 4)).val=1 ∧
      (E (atTime j 6)).val=0 ∧ (E (atTime j 10)).val=0 := by
  intro j
  have hs := block_forced h j
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

private theorem target_at_block {E : Time → Fin 2} {p : Profile} {x : Column}
    (h : Link p x (fullCenterProfile E)) (j : TwelveBlock) (r : Phase12) :
    portFamily (atTime j r).val (E (atTime j r)) =
      portFamily (atTime j r).val
        (terminalBit (firstWord E j) (ninthWord E j) r) := by
  have hd := incoming_bit_projection E p x h j
  have h2 : E (atTime j 2)=1 := Fin.ext hd.1
  have h4 : E (atTime j 4)=1 := Fin.ext hd.2.1
  have h6 : E (atTime j 6)=0 := Fin.ext hd.2.2.1
  have h10 : E (atTime j 10)=0 := Fin.ext hd.2.2.2
  rcases r with ⟨r,hr⟩
  have hc : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨
      r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]
  · exact congrArg (portFamily (atTime j 2).val) h2
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]
  · exact congrArg (portFamily (atTime j 4).val) h4
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]
  · exact congrArg (portFamily (atTime j 6).val) h6
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]
  · rfl
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]
  · exact congrArg (portFamily (atTime j 10).val) h10
  · simp [portFamily,atTime,Nat.add_mod,Nat.mul_mod]

/-- The SAME arbitrary input Link has the constructor's exact target and column.
No assertion about a donor attachment or a replacement incoming profile is made. -/
theorem incoming_column_and_target (E : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (fullCenterProfile E)) :
    x=capColumn (firstWord E) (ninthWord E) ∧
    fullCenterProfile E=centerProfile (firstWord E) (ninthWord E) := by
  constructor
  · funext i
    have hs := (block_forced h (block i)).2.2.2.2 (phase i)
    simpa only [capColumn,index_decompose] using hs
  · funext i
    have hs := target_at_block h (block i) (phase i)
    simpa only [fullCenterProfile,centerProfile,index_decompose] using hs

#print axioms incoming_bit_projection
#print axioms incoming_column_and_target
end Rec0Rotation.CompactSpatialTwelveExtensionNecessary
