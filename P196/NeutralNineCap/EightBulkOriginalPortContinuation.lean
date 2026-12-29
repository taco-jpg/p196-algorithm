import Lean.PrivateName
import P196.NeutralNineCap.EightBulkPhysicalPrefixEdge

/-! A sufficient physical collar transition from the original E8 ports.
No next collar is assumed. A crop-one step separately checks its last,
outside coefficient; a crop-zero growth step checks its delayed high digit.
All carries and emitted coefficients belong to the same original row. -/
namespace NeutralNineCap.EightBulkOriginalPortContinuation

open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPhysicalPrefixEdge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingPortContinuationFacts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingPortContinuationSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))
macro "existingPortContinuationCellsOfList" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_of_list))
macro "existingPortContinuationCellsAdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_add))
macro "existingPortContinuationCellsCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_congr))
macro "existingPortContinuationCellsZip" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_zip))
macro "existingPortContinuationCellsPrevious" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_zip_previous))
macro "existingPortContinuationDigits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.digits_cells))
macro "existingPortContinuationReverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.actual_reverse_cells))
macro "existingPortContinuationReverseOutput" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.reverseOutput))
macro "existingPortContinuationInterior" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkObservedPhysicalTransition
    `NeutralNineCap.EightBulkObservedPhysicalTransition.actual_next_interior))

private theorem original_reverse_output_eq (q : Nat→Nat) (L i : Nat) :
    existingPortContinuationReverseOutput q L i =
      (q i+carry q (L-(i+1)))%10 := by
  rfl

private theorem cells_getD (f : Nat→Nat) (s n i : Nat) (hi : i<n) :
    (cells f s n).getD i 0=f (s+i) := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (cells f (s+1) n).getD i 0=f (s+(i+1))
      have hidx : s+1+i=s+(i+1) := by omega
      rw [←hidx]
      exact ih (s+1) i (by omega)

private theorem original_port_scans (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Nat) (hAd : Admissible L q) (hfit : j+8≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t).getD i 0)
    (hlow : carry q j=lowIn t)
    (hhigh : carry q (L-(j+8))=highIn t) :
    lowWord t=cells (output q) j 8 ∧
    highWord t=cells (existingPortContinuationReverseOutput q L) j 8 := by
  have hlen := (existingPortContinuationFacts t).1
  have hw : cells q j 8=word t := by
    have he := existingPortContinuationCellsOfList q j (word t) (by
      intro i hi
      exact hsource i (by omega))
    simpa only [hlen] using he
  constructor
  · have he := existingPortContinuationDigits q j 8
    rw [hw,hlow] at he
    exact he
  · have he := (existingPortContinuationReverse L q hAd j 8 hfit).2
    rw [hw,hhigh] at he
    exact he

/-- The accepted cyclic bulk output has seven genuine interior emissions.
Its first coefficient remains the original E8 boundary value. -/
private theorem interior_output_tail (L : Nat) (q : Nat→Nat)
    (j : Nat) (t : Fin 304) (hAd : Admissible L q) (hfit : j+8≤L)
    (hlow : lowWord t.val=cells (output q) j 8)
    (hhigh : highWord t.val=
      cells (existingPortContinuationReverseOutput q L) j 8)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length) :
    interiorOutput t.val=
      (if (rightFrameAt t.val).targetLeft.length=0
       then vFirst t.val else vPrev t.val)::
        cells (nextColumns q L) (j+1) 7 := by
  have hloB : output q j=lowB t.val := by
    unfold lowB
    rw [hlow]
    rfl
  have hhiB : existingPortContinuationReverseOutput q L j=highB t.val := by
    unfold highB
    rw [hhigh]
    rfl
  have hglen : (tableFrame (t.val%76)).highLeft0.length=carry q L := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using hclock.symm
  have hboundary :
      lowB t.val+(if carry q L=0 then highB t.val else highA t.val)=
        (if (rightFrameAt t.val).targetLeft.length=0
         then vFirst t.val else vPrev t.val) := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
      List.length_replicate,hglen] using original_boundary_coefficient t
  have hb := carry_bounded q L hAd.2.2.1 L (by omega)
  have hcases : carry q L=0 ∨ carry q L=1 := by omega
  unfold interiorOutput
  rw [hlow,hhigh,hglen]
  rcases hcases with hg0|hg1
  · rw [hg0]
    change (output q j+existingPortContinuationReverseOutput q L j)::
      List.zipWith (·+·) (cells (output q) (j+1) 7)
        (cells (existingPortContinuationReverseOutput q L) (j+1) 7)=_
    rw [hloB,hhiB,existingPortContinuationCellsZip]
    have hh :
        lowB t.val+highB t.val=
          (if (rightFrameAt t.val).targetLeft.length=0
           then vFirst t.val else vPrev t.val) := by
      simpa only [hg0,ite_true] using hboundary
    rw [hh]
    congr 1
    apply existingPortContinuationCellsCongr
    intro i hi
    have he := existingPortContinuationInterior L q hAd (j+1+i)
      (by omega) (by omega)
    simpa only [output,original_reverse_output_eq,hg0,ite_true]
      using he.symm
  · rw [hg1]
    change (output q j+highA t.val)::
      List.zipWith (·+·) (cells (output q) (j+1) 7)
        (cells (existingPortContinuationReverseOutput q L) j 8)=_
    rw [hloB,existingPortContinuationCellsPrevious]
    have hh :
        lowB t.val+highA t.val=
          (if (rightFrameAt t.val).targetLeft.length=0
           then vFirst t.val else vPrev t.val) := by
      simpa only [hg1,Nat.one_ne_zero,ite_false] using hboundary
    rw [hh]
    congr 1
    apply existingPortContinuationCellsCongr
    intro i hi
    have he := existingPortContinuationInterior L q hAd (j+1+i)
      (by omega) (by omega)
    have hp : j+1+i-1=j+i := by omega
    have hs : j+i+1=j+1+i := by omega
    rw [hp] at he
    simpa only [output,original_reverse_output_eq,hs,
      hg1,Nat.one_ne_zero,ite_false] using he.symm

/-- The original source ports and the two branch-specific physical
boundary digits determine the next eight coefficients. The wrap condition
is used only for crop one; the delayed digit only for crop-zero growth.
No target collar or independently selected next row is a premise. -/
theorem original_ports_and_boundary_digits_force_next_collar
    (L : Nat) (q : Nat→Nat) (j : Nat) (t : Fin 304)
    (hAd : Admissible L q) (hfit : j+8≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t.val).getD i 0)
    (hlow : carry q j=lowIn t.val)
    (hhigh : carry q (L-(j+8))=highIn t.val)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length)
    (hwrap : (rightFrameAt t.val).targetLeft.length=1 →
      nextColumns q L (j+8)=vPrev t.val)
    (hdelay : (rightFrameAt t.val).targetLeft.length=0 → carry q L=1 →
      extended q L (L-j)=highA t.val) :
    ∀ i,i<8 →
      nextColumns q L (j+(rightFrameAt t.val).targetLeft.length+i)=
        (word (next t.val)).getD i 0 := by
  have hscans := original_port_scans L q j t.val hAd hfit hsource hlow hhigh
  have htail := interior_output_tail L q j t hAd hfit
    hscans.1 hscans.2 hclock
  have hc : (rightFrameAt t.val).targetLeft.length<2 := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using (existingPortContinuationSchedule t).2.2.2
  have hbulk :
      (interiorOutput t.val).rotateLeft (rightFrameAt t.val).targetLeft.length=
        word (next t.val) := by
    simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
      using original_bulk_step t
  have hcases : (rightFrameAt t.val).targetLeft.length=0 ∨
      (rightFrameAt t.val).targetLeft.length=1 := by omega
  rcases hcases with hc0|hc1
  · have hloB : output q j=lowB t.val := by
      unfold lowB
      rw [hscans.1]
      rfl
    have hhiB : existingPortContinuationReverseOutput q L j=highB t.val := by
      unfold highB
      rw [hscans.2]
      rfl
    have hglen : (tableFrame (t.val%76)).highLeft0.length=carry q L := by
      simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
        using hclock.symm
    have hboundary :
        lowB t.val+(if carry q L=0 then highB t.val else highA t.val)=
          vFirst t.val := by
      have he := original_boundary_coefficient t
      have hc0' : (tableFrame (t.val%76)).targetLeft.length=0 := by
        simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,
          List.length_replicate] using hc0
      simpa only [hglen,hc0',ite_true] using he
    have hhead : nextColumns q L j=vFirst t.val := by
      have hb := carry_bounded q L hAd.2.2.1 L (by omega)
      have hg : carry q L=0 ∨ carry q L=1 := by omega
      rcases hg with hg0|hg1
      · have he := FoldedDecimal.folded_emission_no_overflow q L j
          (by omega) hAd.2.2.2.1 hg0
        have hidx : L-1-j=L-(j+1) := by omega
        rw [hidx] at he
        have he' : nextColumns q L j=
            output q j+existingPortContinuationReverseOutput q L j := by
          simpa only [output,original_reverse_output_eq] using he
        rw [he',hloB,hhiB]
        simpa only [hg0,ite_true] using hboundary
      · have he := FoldedDecimal.folded_emission_overflow q L j
          (by omega) hg1
        change nextColumns q L j=output q j+extended q L (L-j) at he
        rw [he,hloB,hdelay hc0 hg1]
        simpa only [hg1,Nat.one_ne_zero,ite_false] using hboundary
    have hrow : cells (nextColumns q L) j 8=interiorOutput t.val := by
      rw [htail]
      simp only [hc0,ite_true]
      change nextColumns q L j::cells (nextColumns q L) (j+1) 7=
        vFirst t.val::cells (nextColumns q L) (j+1) 7
      rw [hhead]
    rw [hc0,←hrow] at hbulk
    change cells (nextColumns q L) j 8=word (next t.val) at hbulk
    intro i hi
    have he := congrArg (fun A : List Nat=>A.getD i 0) hbulk
    change (cells (nextColumns q L) j 8).getD i 0 =
      (word (next t.val)).getD i 0 at he
    rw [cells_getD (nextColumns q L) j 8 i hi] at he
    simpa only [hc0,Nat.add_zero] using he
  · have htail1 : interiorOutput t.val=
        vPrev t.val::cells (nextColumns q L) (j+1) 7 := by
      simpa only [hc1,Nat.one_ne_zero,ite_false] using htail
    rw [hc1,htail1] at hbulk
    change cells (nextColumns q L) (j+1) 7++[vPrev t.val]=
      word (next t.val) at hbulk
    have hrow := existingPortContinuationCellsAdd (nextColumns q L) (j+1) 7 1
    have hidx : j+1+7=j+8 := by omega
    rw [hidx] at hrow
    change cells (nextColumns q L) (j+1) 8=
      cells (nextColumns q L) (j+1) 7++[nextColumns q L (j+8)] at hrow
    rw [hwrap hc1] at hrow
    have htarget := hrow.trans hbulk
    intro i hi
    have he := congrArg (fun A : List Nat=>A.getD i 0) htarget
    change (cells (nextColumns q L) (j+1) 8).getD i 0 =
      (word (next t.val)).getD i 0 at he
    rw [cells_getD (nextColumns q L) (j+1) 8 i hi] at he
    simpa only [hc1] using he

/-- A physical prefix Step with the target-collar hypothesis replaced
by the sufficient original-port and boundary conditions above. -/
theorem original_ports_and_boundary_digits_force_prefix_step
    (L : Nat) (q : Nat→Nat) (j : Nat) (t : Fin 304)
    (hAd : Admissible L q) (hpos : 0<j) (hfit : j+15≤L)
    (hsource : ∀ i,i<8→q (j+i)=(word t.val).getD i 0)
    (hlow : carry q j=lowIn t.val)
    (hhigh : carry q (L-(j+8))=highIn t.val)
    (hclock : carry q L=(rightFrameAt t.val).highLeft0.length)
    (hwrap : (rightFrameAt t.val).targetLeft.length=1 →
      nextColumns q L (j+8)=vPrev t.val)
    (hdelay : (rightFrameAt t.val).targetLeft.length=0 → carry q L=1 →
      extended q L (L-j)=highA t.val) :
    Step t (cells q (j+8) 7)
      (cells (nextColumns q L)
        (j+(rightFrameAt t.val).targetLeft.length+8) 7)
      (carry q (L-(j+15))) := by
  exact actual_collar_prefix_step L q j t hAd hpos hfit hsource
    (original_ports_and_boundary_digits_force_next_collar L q j t hAd
      (by omega) hsource hlow hhigh hclock hwrap hdelay)

end NeutralNineCap.EightBulkOriginalPortContinuation
