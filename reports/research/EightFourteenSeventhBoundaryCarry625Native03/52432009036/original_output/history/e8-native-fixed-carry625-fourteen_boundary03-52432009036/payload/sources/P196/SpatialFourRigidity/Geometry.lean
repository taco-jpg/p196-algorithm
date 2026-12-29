import P196.SpatialFourRigidity.Coordinates
import P196.PeriodicCapGluing.SpatialRotation

/-! Exact pending Main geometry proofs, separated from Local/Physical/Cone.
Only two helper visibility modifiers change for later Main reuse. -/
namespace SpatialFourRigidity
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N228SpatialFourBulk N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The existing spatial-four phase table in fixed physical coordinates.
This is only a coordinate identification of its already checked orbit. -/
private theorem physical_bulk_data : ∀ t : Fin 76, ∀ s : Fin 4,
    cell t.val s.val=wave (t.val+2*displacement t.val+2*s.val) := by
  decide +kernel

theorem cell_reference (t s : Nat) :
    cell t s=wave (t+2*displacement t+2*s) := by
  have he := physical_bulk_data ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩
  have hc : cell (t%76) (s%4)=cell t s := by simp only [cell,Nat.mod_mod]
  rw [hc] at he
  rw [he]
  apply wave_congr
  change (t%76+2*displacement (t%76)+2*(s%4))%8 =
    (t+2*displacement t+2*s)%8
  have hd : displacement t = displacement (t%76)+10*(t/76) := by
    unfold displacement
    have ht : t*10 = (t%76)*10+76*(10*(t/76)) := by
      have hsplit := Nat.mod_add_div t 76
      omega
    rw [ht,Nat.add_mul_div_left _ _ (by decide : 0<76)]
  rw [hd]
  omega

private theorem left_step_width (t s : Nat) (P P' : List Nat)
    (h : Accept (leftFrameAt t s) (P++word t s) (P'++word (t+1) s)) :
    P.length=P'.length := by
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hl := hf.highLeft
  have hs := hf.highSum
  have ht := hf.targetSum
  have he := congrArg List.length h.2.2.1
  simp only [frameWindow,window,leftFrameAt,PeriodicCapGluing.leftFrame,ite_self,
    List.length_zipWith,List.length_append,List.length_reverse,digits_length,
    List.length_cons,List.length_nil,List.length_replicate,N228SpatialFourBulk.word] at he
  split at he <;> omega

theorem left_width (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps228 P s) : ∀ t, t<228 → (P t).length=(P 0).length := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := left_step_width t s (P t) (P ((t+1)%228)) (h t (by omega))
    rw [Nat.mod_eq_of_lt ht] at he
    exact he.symm.trans (ih (by omega))

def strip (t s n : Nat) : List Nat :=
  (List.range n).map (fun i => cell t (s+i))

private theorem strip_length (t s n : Nat) : (strip t s n).length=n := by
  simp only [strip,List.length_map,List.length_range]

private theorem extendLeft_strip (P : Nat → List Nat) (s n t : Nat) :
    extendLeft P s n t=P t++strip t s n := by
  induction n with
  | zero => simp only [extendLeft,strip,List.range_zero,List.map_nil,List.append_nil]
  | succ n ih =>
    simp only [extendLeft,shiftLeft,ih,strip,List.range_succ,List.map_append,
      List.map_cons,List.map_nil,List.append_assoc]

private theorem strip_get (t s n i : Nat) (hi : i<n) :
    (strip t s n).getD i 0=cell t (s+i) := by
  simp only [strip,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hi,Option.map_some',Option.getD_some]

/-- Read only the added portion of the verified one-cell extension.
The coefficient comes from the actual assembled finite source word. -/
theorem pumped_read (P R : Nat → List Nat) (s n L t c : Nat)
    (hL : (P (t%228)).length=L)
    (hl : displacement t+L≤c) (hr : c<displacement t+L+n) :
    column (PeriodicCapGluing.SpatialFour.seam (extendLeft P s n) R (s+n)) t c=
      reference (s+3*L) t c := by
  have ho := origin_left t
  have hp : ((pieces t).left++P (t%228)).length≤c-origin t := by
    simp only [List.length_append,hL]
    omega
  have hi : c-origin t-((pieces t).left++P (t%228)).length<n := by
    simp only [List.length_append,hL]
    omega
  change (((pieces t).left++
    PeriodicCapGluing.SpatialFour.seam (extendLeft P s n) R (s+n) (t%228))++
    (pieces t).right).getD (c-origin t) 0=_
  simp only [PeriodicCapGluing.SpatialFour.seam,Nat.mod_mod,extendLeft_strip]
  rw [show (pieces t).left++
      (((P (t%228)++strip (t%228) s n)++word (t%228) (s+n))++
        (word (t%228) (s+n)++R (t%228)))++(pieces t).right =
      ((pieces t).left++P (t%228))++
        (strip (t%228) s n++
          (word (t%228) (s+n)++word (t%228) (s+n)++R (t%228)++(pieces t).right)) by
      simp only [List.append_assoc]]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hp]
  rw [List.getElem?_append_left (by simpa only [strip_length] using hi)]
  change (strip (t%228) s n).getD
    (c-origin t-((pieces t).left++P (t%228)).length) 0=_
  rw [strip_get _ _ _ _ hi,cell_mod228,cell_reference]
  apply wave_congr
  simp only [List.length_append,hL,reference]
  omega

theorem pumped_width (P R : Nat → List Nat) (s n : Nat) :
    WidthAtLeast (PeriodicCapGluing.SpatialFour.seam (extendLeft P s n) R (s+n)) n := by
  intro t
  simp only [PeriodicCapGluing.SpatialFour.seam,List.length_append,extendLeft_length,
    N228SpatialFourBulk.word,List.length_cons,List.length_nil]
  omega

#print axioms cell_reference
#print axioms left_width
#print axioms pumped_read
#print axioms pumped_width
end SpatialFourRigidity
