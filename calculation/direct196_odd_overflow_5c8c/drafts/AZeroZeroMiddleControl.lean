import P196.Direct196Overflow.AZeroMaskedCentreModel

/-!
An unbounded zero-middle family in the exact normalizer model.
This is a terminal-state control, not a path from the fixed ten-row
prefix and not an ordinary196 history. It prevents treating the few
observed terminal potentials as a universal centre classification.
-/
namespace Direct196Overflow.AZeroZeroMiddleControl

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroTenLayerStrip
open Direct196Overflow.AZeroMaskedCentre

set_option autoImplicit false
set_option Elab.async false

def zeroPort (growth : Nat) : State :=
  ⟨growth,0,0,if growth = 0 then -1 else 0,true⟩

def flags : List Nat := [1,1,0,0,0,0,1,0,1,0]

def ports : List State := flags.map zeroPort

private theorem normalize_zeros (n : Nat) :
    normalizeMiddle (List.replicate n 0) 0 =
      (List.replicate n 0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ,normalizeMiddle,
        Nat.zero_add,Nat.zero_div,Nat.zero_mod,ih]

private theorem paired_zeros (n : Nat) :
    pairedMiddle (List.replicate n 0) = List.replicate n 0 := by
  unfold pairedMiddle
  rw [List.reverse_replicate]
  induction n with
  | zero => rfl
  | succ n ih =>
      simpa only [List.replicate_succ,List.zipWith_cons_cons,Nat.zero_add]
        using congrArg (List.cons 0) ih

private theorem middle_zeros (growth n : Nat) :
    middleStep (zeroPort growth) (List.replicate n 0) =
      some (List.replicate (n + if growth = 0 then 0 else 1) 0) := by
  have happ : List.replicate n 0 ++ [0] = List.replicate (n+1) 0 := by
    rw [List.replicate_add]
    rfl
  by_cases hg : growth = 0
  · simp only [middleStep,zeroPort,normalize_zeros,if_pos rfl,
      delayedMiddle,hg,if_true,List.append_nil,Nat.add_zero,paired_zeros]
  · simp only [middleStep,zeroPort,normalize_zeros,if_pos rfl,
      delayedMiddle,hg,if_false,Int.toNat_zero,happ,paired_zeros]

private theorem middle_mask_zeros (row n : Nat) :
    middleMask row (List.replicate n 0) = 0 := by
  simp [middleMask]

private theorem finish_zeros (rows : List Nat) (row n mask : Nat) :
    finishMiddle row (rows.map zeroPort) (List.replicate n 0) mask =
      some mask := by
  induction rows generalizing row n mask with
  | nil =>
      simp [finishMiddle]
  | cons growth rows ih =>
      simp only [List.map_cons,finishMiddle,middle_zeros,
        middle_mask_zeros,Nat.or_zero]
      exact ih (row+1) (n + if growth = 0 then 0 else 1) mask

/-- Arbitrarily long zero middles pass all ten exact carry meetings.
No compatible consumed prefix or mask provenance is supplied here. -/
theorem zero_middle_family (n mask : Nat) :
    finishMiddle 0 ports (List.replicate n 0) mask = some mask := by
  exact finish_zeros flags 0 n mask

def potential (ss : List State) : Int :=
  match ss with
  | [] => 0
  | s :: tail =>
      (2 : Int)^tail.length *
        (10*(s.low : Int) - (s.high : Int) +
          if s.overflow = 0 then 0 else (s.delay.toNat : Int)) +
        potential tail

/-- This explicit original flag vector has total potential0, while
the exact middle calculation accepts an already accumulated mask7. -/
theorem zero_potential_full_mask_terminal (n : Nat) :
    ports.map State.overflow = [1,1,0,0,0,0,1,0,1,0] ∧
      potential ports = 0 ∧
      finishMiddle 0 ports (List.replicate n 0) 7 = some 7 := by
  refine ⟨rfl,rfl,zero_middle_family n 7⟩


/-- A second explicit terminal control. Its middle supplies the I/G
bits while the input mask supplies K. This disproves a universal
terminal bound C_G<=3, independently of the missing prefix path. -/
def mixedPorts : List State :=
  [⟨1,0,0,0,true⟩,⟨1,1,0,0,true⟩,
   ⟨0,1,0,-1,true⟩,⟨0,0,0,-1,true⟩,
   ⟨0,0,0,-1,true⟩,⟨0,0,1,-1,true⟩,
   ⟨1,0,0,4,true⟩,⟨0,0,1,-1,true⟩,
   ⟨1,0,0,6,true⟩,⟨0,0,1,-1,true⟩]

def tailCarryPotential (ss : List State) : Nat :=
  let g := ss.getD 7 (zeroPort 0)
  let f := ss.getD 8 (zeroPort 0)
  let e := ss.getD 9 (zeroPort 0)
  4*(g.low+g.high) + 2*(f.low+f.high) + e.low+e.high

theorem mixed_terminal_full_mask :
    mixedPorts.map State.overflow = flags ∧
      finishMiddle 0 mixedPorts [] 1 = some 7 ∧
      potential mixedPorts = 3863 ∧
      tailCarryPotential mixedPorts = 5 := by
  decide +kernel


/-- The empty first middle also permits root carry1. All later
middle rows are unchanged; the weighted root potential increases4608. -/
def mixedHighRootPorts : List State :=
  ⟨1,1,1,0,true⟩ :: mixedPorts.tail

/-- The terminal feature point (8471,5) is the convex combination
with weights192,241,335 over768 of the three displayed points.
Thus every affine lower bound holding at those points also holds at
this valid terminal. Their saved prefix-path provenance is separate. -/
theorem high_root_terminal_affine_barrier :
    finishMiddle 0 mixedHighRootPorts [] 1 = some 7 ∧
      potential mixedHighRootPorts = 8471 ∧
      tailCarryPotential mixedHighRootPorts = 5 ∧
      ∀ a b c : Int,
        c ≤ 1511*a+8*b →
        c ≤ 8111*a+4*b →
        c ≤ 12719*a+4*b →
        c ≤ 8471*a+5*b := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro a b c h1 h2 h3
  omega


private theorem zero_port_loop (growth : Nat) :
    Transition (zeroPort growth) 0 (zeroPort growth) ∧
      emit (zeroPort growth) 0 (zeroPort growth).high = 0 := by
  by_cases hg : growth = 0 <;>
    simp [Transition,nextState,emit,zeroPort,hg]

private theorem zero_raw_columns (rows : List Nat) :
    RawColumn (List.replicate (rows.length+1) none)
      (rows.map zeroPort) (rows.map zeroPort)
      (List.replicate (rows.length+1) 0) := by
  induction rows with
  | nil =>
      exact RawColumn.nil none 0 (by simp [Allows]) (Or.inl rfl)
  | cons growth rows ih =>
      change RawColumn (none :: List.replicate (rows.length+1) none)
        (zeroPort growth :: rows.map zeroPort)
        (zeroPort growth :: rows.map zeroPort)
        (0 :: List.replicate (rows.length+1) 0)
      exact RawColumn.cons (by simp [Allows]) (zero_port_loop growth).1
        (zero_port_loop growth).2 ih

/-- After fixed-prefix and Route constraints end, this port tuple has
an exact original zero-column self-loop and accepts every zero middle.
This is conditional padding, not a proof that the tuple is reachable. -/
theorem zero_tail_padding (route mask n : Nat) :
    RawColumn (List.replicate 11 none) ports ports (List.replicate 11 0) ∧
      OriginalMaskedStep (⟨List.replicate 11 none,false⟩ : Spec)
        (⟨⟨ports,route⟩,mask⟩ : MaskedNode)
        (⟨⟨ports,route⟩,mask⟩ : MaskedNode) ∧
      finishMiddle 0 ports (List.replicate n 0) mask = some mask := by
  have hcolumn : RawColumn (List.replicate 11 none) ports ports
      (List.replicate 11 0) := zero_raw_columns flags
  refine ⟨hcolumn,?_,zero_middle_family n mask⟩
  refine ⟨0,List.replicate 10 0,by decide,hcolumn,?_,?_⟩
  · simp [routeChoices]
  · simp [columnMask]

#print axioms zero_middle_family
#print axioms zero_potential_full_mask_terminal
#print axioms mixed_terminal_full_mask
#print axioms high_root_terminal_affine_barrier
#print axioms zero_tail_padding

end Direct196Overflow.AZeroZeroMiddleControl
