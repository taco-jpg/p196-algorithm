import P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
import P196.NeutralNineCap.EightBulkSparseBadBlocks

/-! One coherent finite physical collar history.
The full admissible rows, their widths, and their cuts are fixed together.
The next physical width, the fifteen required successor coordinates,
the literal304-phase collars, and the original target-crop displacement
are explicit fields. The seven-prefix inlet is the original reverse
carry of that same source row. HeadRigid7 remains a premise.
No existence of this history, actual196 incidence, or P196 verdict is
asserted. Source-only, pending native verification. -/
namespace NeutralNineCap.EightBulkFinitePhysicalHistory

open DecimalDigits FoldedDecimal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPhysicalPrefixEdge
open NeutralNineCap.EightBulkPrefixEventual
open NeutralNineCap.EightBulkSparseBadBlocks

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingHistoryCellsLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_length))
macro "existingHistoryCellsCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhysicalPrefixEdge
    `NeutralNineCap.EightBulkPhysicalPrefixEdge.cells_congr))

/-- A single finite sequence of full admissible rows with coherent
physical windows. Only the fifteen target coordinates required below
are used by column_step; width_step retains the exact full next width.
All conditions include the terminal row when that row is inspected. -/
structure PhysicalHistory (T : Nat) where
  width : Nat → Nat
  columns : Nat → Nat → Nat
  cut : Nat → Nat
  admissible : ∀ s, s≤T → Admissible (width s) (columns s)
  positive_cut : ∀ s, s≤T → 0<cut s
  fits : ∀ s, s≤T → cut s+15≤width s
  literal_collar : ∀ s, s≤T → ∀ i, i<8 →
    columns s (cut s+i)=(word (s%304)).getD i 0
  width_step : ∀ s, s<T →
    width (s+1)=nextWidth (columns s) (width s)
  column_step : ∀ s, s<T → ∀ i, i<15 →
    columns (s+1) (cut (s+1)+i)=
      nextColumns (columns s) (width s) (cut (s+1)+i)
  crop_step : ∀ s, s<T →
    cut (s+1)=cut s+(rightFrameAt s).targetLeft.length

/-- The same seven original coefficients following the actual collar. -/
def historyPrefix {T : Nat} (H : PhysicalHistory T) (s : Nat) : List Nat :=
  cells (H.columns s) (H.cut s+8) 7

/-- The original source-row reverse inlet at the end of its15-cell
collar-plus-prefix window. No independently chosen inlet is introduced. -/
def historyInlet {T : Nat} (H : PhysicalHistory T) (s : Nat) : Nat :=
  carry (H.columns s) (H.width s-(H.cut s+15))

private theorem cells_bounded (q : Nat → Nat) (a n : Nat)
    (hb : ∀ i, i<n → q (a+i)≤18) : bounded (cells q a n) := by
  induction n generalizing a with
  | zero =>
    intro x hx
    cases hx
  | succ n ih =>
    have ha : q a≤18 := by
      simpa only [Nat.add_zero] using hb 0 (by omega)
    have ht : bounded (cells q (a+1) n) := by
      apply ih (a+1)
      intro i hi
      have he : a+1+i=a+(i+1) := by omega
      rw [he]
      exact hb (i+1) (by omega)
    intro x hx
    change x∈q a::cells q (a+1) n at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    · exact ht x hx

private theorem history_row (T : Nat) (H : PhysicalHistory T)
    (s : Nat) (hs : s≤T) :
    (historyPrefix H s).length=7 ∧ bounded (historyPrefix H s) ∧
      historyInlet H s≤1 ∧
      (historyPrefix H s).headD 0=H.columns s (H.cut s+8) := by
  have hAd := H.admissible s hs
  have hfit := H.fits s hs
  have hlen : (historyPrefix H s).length=7 := by
    exact existingHistoryCellsLength (H.columns s) (H.cut s+8) 7
  have hbound : bounded (historyPrefix H s) := by
    apply cells_bounded
    intro i hi
    exact hAd.2.2.1 (H.cut s+8+i) (by omega)
  have hin : historyInlet H s≤1 := by
    exact carry_bounded (H.columns s) (H.width s) hAd.2.2.1
      (H.width s-(H.cut s+15)) (by omega)
  exact ⟨hlen,hbound,hin,rfl⟩

private theorem history_step (T : Nat) (H : PhysicalHistory T)
    (s : Nat) (hs : s<T) :
    Step (EightBulkTwoColumnGraph.clock s)
      (historyPrefix H s) (historyPrefix H (s+1)) (historyInlet H s) := by
  have hs0 : s≤T := by omega
  have hs1 : s+1≤T := by omega
  have hcrop :
      H.cut (s+1)=H.cut s+(rightFrameAt (s%304)).targetLeft.length := by
    simpa only [existingPrefixFrameClock s] using H.crop_step s hs
  have hword :
      word (EightBulkRotation.next (s%304))=word ((s+1)%304) :=
    (existingPrefixNextWordClock s).trans (existingPrefixWordClock (s+1)).symm
  have htarget : ∀ i, i<8 →
      nextColumns (H.columns s) (H.width s)
        (H.cut s+(rightFrameAt (s%304)).targetLeft.length+i)=
        (word (EightBulkRotation.next (s%304))).getD i 0 := by
    intro i hi
    rw [←hcrop]
    calc
      nextColumns (H.columns s) (H.width s) (H.cut (s+1)+i)=
          H.columns (s+1) (H.cut (s+1)+i) :=
        (H.column_step s hs i (by omega)).symm
      _=(word ((s+1)%304)).getD i 0 := H.literal_collar (s+1) hs1 i hi
      _=(word (EightBulkRotation.next (s%304))).getD i 0 :=
        congrArg (fun A : List Nat => A.getD i 0) hword.symm
  have edge := actual_collar_prefix_step (H.width s) (H.columns s)
    (H.cut s) (EightBulkTwoColumnGraph.clock s) (H.admissible s hs0)
    (H.positive_cut s hs0) (H.fits s hs0)
    (H.literal_collar s hs0) htarget
  have hprefix :
      cells (nextColumns (H.columns s) (H.width s))
        (H.cut s+(rightFrameAt (s%304)).targetLeft.length+8) 7=
        historyPrefix H (s+1) := by
    rw [←hcrop]
    unfold historyPrefix
    apply existingHistoryCellsCongr
    intro i hi
    have he : H.cut (s+1)+8+i=H.cut (s+1)+(8+i) := by omega
    simpa only [he] using (H.column_step s hs (8+i) (by omega)).symm
  dsimp only [EightBulkTwoColumnGraph.clock] at edge
  rw [hprefix] at edge
  exact edge

/-- Every edge of the ONE finite physical history gives the original
seven-prefix Step, with the same actual source reverse inlet. The
terminal prefix, its bound, and its actual first coefficient are retained. -/
theorem finite_physical_prefix_trace (T : Nat) (H : PhysicalHistory T) :
    (∀ s, s≤T →
      (historyPrefix H s).length=7 ∧ bounded (historyPrefix H s) ∧
        historyInlet H s≤1 ∧
        (historyPrefix H s).headD 0=H.columns s (H.cut s+8)) ∧
    (∀ s, s<T →
      Step (EightBulkTwoColumnGraph.clock s)
        (historyPrefix H s) (historyPrefix H (s+1)) (historyInlet H s)) := by
  exact ⟨fun s hs => history_row T H s hs,fun s hs => history_step T H s hs⟩

/-- Conditional finite quiet-block bound on the original physical
coefficients. The full history premises and HeadRigid7 are explicit;
no physical history or actual196 collar occurrence is constructed. -/
theorem finite_physical_quiet_block
    (H : PhysicalHistory (304*(19^7))) (hrigid : HeadRigid 7) :
    ∃ i, i<19^7 ∧ ∀ s, s<304 →
      H.columns (304*i+s) (H.cut (304*i+s)+8)=
        (word (304*i+s)).headD 0 := by
  have trace := finite_physical_prefix_trace (304*(19^7)) H
  have hrow : ∀ s, s≤304*(19^7) →
      (historyPrefix H s).length=7 ∧ bounded (historyPrefix H s) ∧
        historyInlet H s≤1 := by
    intro s hs
    have h := trace.1 s hs
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨i,hi,hheads⟩ := finite_prefix_quiet_block 7
    (historyPrefix H) (historyInlet H) hrigid hrow trace.2
  refine ⟨i,hi,?_⟩
  intro s hs
  have ht : 304*i+s≤304*(19^7) := by omega
  exact (trace.1 (304*i+s) ht).2.2.2.symm.trans (hheads s hs)

/-- Sparse selected bad blocks are impossible in the same coherent
finite physical history under HeadRigid7. The selected boundaries are
ordered inside the one finite horizon; they are not treated as new
successive physical rows. -/
theorem no_many_bad_physical_blocks (N : Nat)
    (H : PhysicalHistory (304*N)) (select : Nat → Nat)
    (hrigid : HeadRigid 7)
    (hselect : ∀ n, n≤19^7 → select n≤N)
    (hstrict : ∀ i j, i<j → j≤19^7 → select i<select j)
    (hbad : ∀ i, i<19^7 → ∃ s, s<304 ∧
      H.columns (304*select i+s) (H.cut (304*select i+s)+8)≠
        (word (304*select i+s)).headD 0) : False := by
  have trace := finite_physical_prefix_trace (304*N) H
  have hrow : ∀ s, s≤304*N →
      (historyPrefix H s).length=7 ∧ bounded (historyPrefix H s) ∧
        historyInlet H s≤1 := by
    intro s hs
    have h := trace.1 s hs
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  apply no_many_bad_prefix_blocks 7 N (historyPrefix H) (historyInlet H)
    select hrigid hrow trace.2 hselect hstrict
  intro i hi
  obtain ⟨s,hs,hbadHead⟩ := hbad i hi
  have hsi := hstrict i (i+1) (by omega) (by omega)
  have hsn := hselect (i+1) (by omega)
  have ht : 304*select i+s≤304*N := by omega
  refine ⟨s,hs,?_⟩
  intro hhead
  exact hbadHead ((trace.1 (304*select i+s) ht).2.2.2.symm.trans hhead)

#print axioms finite_physical_prefix_trace
#print axioms finite_physical_quiet_block
#print axioms no_many_bad_physical_blocks

end NeutralNineCap.EightBulkFinitePhysicalHistory
