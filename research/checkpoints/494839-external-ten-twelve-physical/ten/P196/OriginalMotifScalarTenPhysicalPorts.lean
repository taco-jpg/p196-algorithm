import P196.OriginalMotifScalarTenCalendar
import P196.OriginalMotifScalarEightPhysicalPorts

/-! SOURCE_ONLY_UNCOMPILED. Original canonical digit and carry
endpoint adapter for the ten-clock graph. Reuse the period-independent
packed step and homogeneous middle-column theorems verbatim. -/
namespace P196.OriginalMotifScalarTenPhysicalPorts
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenCalendar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- The physical delayed slot at positive cut i is the raw upper
output at the preceding column i-1, hence numeric index W-i.
At cut zero each growth slot begins with the actual overflow digit 1. -/
def physicalPort10 (m : Nat) (e : Nat → Nat → Nat)
    (W : Nat → Nat) (i : Nat) : Nat :=
  port10 m
    (fun t => carry (columnSum (e t) (W t)) i)
    (fun t => carry (columnSum (e t) (W t)) (W t-i))
    (fun t => if i=0 then 1 else output (columnSum (e t) (W t)) (W t-i))

/-- For the actual original packed trajectory of ANY positive cap
width, the common cut S+1 has exactly the previously published
homogeneous terminal code. Seven initial middle digits give the
needed two adjacent columns at all ten phases; no finite bound on
S, cap value, or original ancestry is used. -/
theorem packed_legal_ten_ports
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    physicalPort10 (mask10 g) e W 0=initialPort10 (mask10 g) ∧
      physicalPort10 (mask10 g) e W (S+1)=terminalPort10 (mask10 g) (d 0) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => change 7≤7; exact Nat.le_refl _
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hbound : ∀ t i, i≤W t → carry (q t) i≤1 := by
    intro t i hi
    have ht := h t
    obtain ⟨hx,hyl,hyu,_,_,_,hd,_,_,_,_,_⟩ := ht
    have hc : Canonical (scalarPacked S (M t) (x t) (y t) (d t))
        (e t) (W t) :=
      scalar_packed_canonical S (M t) _ _ _ hS hx hyl hyu (by omega)
    exact carry_bounded _ _ (columnSum_bounded _ _ hc.2.1) i hi
  have hg : ∀ t, t<10 → g t≤1 := by
    intro t _
    obtain ⟨_,_,_,_,_,_,_,_,hb,_,_,_⟩ := h t
    exact hb
  obtain ⟨hd0,hd⟩ := ten_phase_digits S x y d g h
  have hcol : ∀ t i, t<10 → S≤i → i<S+M t →
      q t i=2*phaseDigit (d 0) t := by
    intro t i ht hli hui
    have hc := P196.OriginalMotifScalarEightPhysicalPorts.packed_middle_column S (M t) (x t) (y t) (d t) i hli hui
    change columnSum (e t) (W t) i=2*phaseDigit (d 0) t
    rw [←hd t ht]
    exact hc
  change physicalPort10 (mask10 g) e W 0=initialPort10 (mask10 g) ∧
      physicalPort10 (mask10 g) e W (S+1)=terminalPort10 (mask10 g) (d 0)
  constructor
  · unfold physicalPort10
    apply ten_initial_of_cells g _ _ _ hg
    · intro t _
      rfl
    · intro t _
      simp only [Nat.sub_zero]
      exact (P196.OriginalMotifScalarEightPhysicalPorts.packed_legal_edge_columns S (M t) _ _ _ _ _ _ _ hS (h t)).1
    · intro t _
      simp
  · change port10 (mask10 g)
      (fun t => carry (q t) (S+1))
      (fun t => carry (q t) (W t-(S+1)))
      (fun t => if S+1=0 then 1 else output (q t) (W t-(S+1))) =
        terminalPort10 (mask10 g) (d 0)
    apply ten_middle_terminal_of_cells (mask10 g) (d 0)
      (fun t => carry (q t) S)
      (fun t => carry (q t) (W t-1-(S+1))) _ _ _ hd0
    · intro t _
      have hm := hM t
      apply hbound
      dsimp [W]
      omega
    · intro t _
      apply hbound
      omega
    · intro t ht
      change (q t S+carry (q t) S)/10=
        (2*phaseDigit (d 0) t+carry (q t) S)/10
      have hm := hM t
      rw [hcol t S ht (Nat.le_refl _) (by omega)]
    · intro t ht
      have hm := hM t
      have hidx : W t-(S+1)=(W t-1-(S+1))+1 := by dsimp [W]; omega
      have hl : S≤W t-1-(S+1) := by dsimp [W]; omega
      have hu : W t-1-(S+1)<S+M t := by dsimp [W]; omega
      calc
        carry (q t) (W t-(S+1)) =
          carry (q t) ((W t-1-(S+1))+1) := congrArg (carry (q t)) hidx
        _ = (q t (W t-1-(S+1))+carry (q t) (W t-1-(S+1)))/10 := rfl
        _ = (2*phaseDigit (d 0) t+carry (q t) (W t-1-(S+1)))/10 := by
          rw [hcol t _ ht hl hu]
    · intro t ht
      have hm := hM t
      have hl : S≤W t-(S+1) := by dsimp [W]; omega
      have hu : W t-(S+1)<S+M t := by dsimp [W]; omega
      simp only [show S+1≠0 by omega,if_false,output,hcol t _ ht hl hu]

#print axioms packed_legal_ten_ports
end P196.OriginalMotifScalarTenPhysicalPorts
