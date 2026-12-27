import P196.NeutralNineCap.EightBulkFullCapAlternatingExclusion

/-!
SOURCE ONLY, UNCOMPILED. This separate successor leaves the frozen six-module
eighteen-endpoint cohort unchanged.

An actual phase-seven nine transports a nonzero phase-six residue across its
two source coefficients. Both phase-six outgoing scan equalities are proved,
not assumed. The actual last phase-six coefficient supplies residue four.
Consequently a supplied phase-seven suffix of nines has a forced alternating
four/five residue profile to its left endpoint. If that suffix covers every
internal cap edge, the pending full-cap exclusion applies.

The final statements require a non-nine phase-seven coefficient at a complete
row index from 9 through 7+width. They do not assert a phase-eight interval
occurrence, an original196 bridge, or an unconditional absence of returns.
-/
namespace NeutralNineCap.EightBulkPhaseSevenNineDefect

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFullCapAlternatingExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingNineDefectActual" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))

macro "existingNineDefectWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingNineDefectFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

macro "existingNineDefectPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingNineDefectCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingNineDefectLowBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_bound))

macro "existingNineDefectHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingNineDefectLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingNineDefectHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

private theorem actual_length
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (word u).length=8 := (existingNineDefectPorts u).1
  have hr := existingNineDefectWidth k R hk h u
  simp only [fullRow,List.length_append,hw,hr]

/-- The nonzero residue excludes precisely the source multiples of nine.
No equality between the two outgoing scans is a premise. -/
private theorem nine_nonzero_pair
    (a b l h p q : Nat)
    (_ha : a≤18) (_hb : b≤18) (_hl : l≤1) (_hh : h≤1)
    (hp : p=(a+l)/10) (hq : q=(b+h)/10)
    (row : (b+p)%10+(a+q)%10=9) (nonzero : b%9≠0) :
    a%9≠0 ∧ a%9+b%9=9 ∧ (a+q)/10=p ∧ (b+p)/10=q := by
  have brange : (1≤b ∧ b≤8) ∨ (10≤b ∧ b≤17) := by omega
  rcases brange with small | large
  · have qzero : q=0 := by omega
    by_cases asmall : a≤8
    · have pzero : p=0 := by omega
      rw [pzero,qzero] at row ⊢
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    · by_cases anine : a=9
      · subst a
        have pbit : p≤1 := by omega
        rw [qzero] at row
        omega
      · have pone : p=1 := by omega
        rw [pone,qzero] at row ⊢
        refine ⟨?_,?_,?_,?_⟩ <;> omega
  · have qone : q=1 := by omega
    by_cases asmall : a≤8
    · have pzero : p=0 := by omega
      rw [pzero,qone] at row ⊢
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    · by_cases anine : a=9
      · subst a
        have pbit : p≤1 := by omega
        rw [qone] at row
        omega
      · have pone : p=1 := by omega
        rw [pone,qone] at row ⊢
        refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- Target nine alone is insufficient: the exceptional pair has opposite
actual outer bits and opposite outgoing scans. This is only a closed
scalar example, not a complete row or a returning history. -/
private theorem nine_target_unequal_exits :
    let a : Nat := 9
    let b : Nat := 9
    let l : Nat := 0
    let h : Nat := 1
    let p := (a+l)/10
    let q := (b+h)/10
    (b+p)%10+(a+q)%10=9 ∧ b%9=0 ∧
      (a+q)/10≠p ∧ (b+p)/10≠q := by
  decide

/-- One SAME actual even-six edge propagates a nonzero right source
residue to its left neighbor and synchronizes both source exits. The
source cells are 8+r and 8+r+1; the phase-seven target is 8+r+1. -/
theorem returning_phase_seven_nine_nonzero_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+1<(R 0).length)
    (hnine : cell (fullRow k R 7) (8+r+1)=9)
    (hnonzero : cell (fullRow k R 6) (8+r+1)%9≠0) :
    cell (fullRow k R 6) (8+r)%9≠0 ∧
    cell (fullRow k R 6) (8+r)%9+
        cell (fullRow k R 6) (8+r+1)%9=9 ∧
    highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r)=
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1) ∧
    highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+1)=
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+2) := by
  have actual : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingNineDefectActual k R hk h 6
  let a := cell (fullRow k R 6) (8+r)
  let b := cell (fullRow k R 6) (8+r+1)
  let l := lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)
  let s := highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+2)
  let p := lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1)
  let q := highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+1)
  have high_in : (rightFrameAt 6).highIn≤1 :=
    existingNineDefectFrameHigh 6
  have ab : a≤18 := existingNineDefectCellBound _ actual.1 _
  have bb : b≤18 := existingNineDefectCellBound _ actual.1 _
  have lb : l≤1 := existingNineDefectLowBound _ actual.1 _ _ (low_in_le 6)
  have sb : s≤1 := existingNineDefectHighBound _ actual.1 _ _ high_in
  have lo0 : p=(a+l)/10 :=
    existingNineDefectLowSucc (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)
      (by rw [actual_length k R hk h]; omega)
  have hi0 :
      highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r)=(a+q)/10 :=
    existingNineDefectHighSucc (fullRow k R 6) (rightFrameAt 6).highIn (8+r)
      (by rw [actual_length k R hk h]; omega)
  have lo1 :
      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+2)=(b+p)/10 := by
    have step := existingNineDefectLowSucc
      (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1)
      (by rw [actual_length k R hk h]; omega)
    simpa only [b,p,Nat.add_assoc] using step
  have hi1 : q=(b+s)/10 := by
    have step := existingNineDefectHighSucc
      (fullRow k R 6) (rightFrameAt 6).highIn (8+r+1)
      (by rw [actual_length k R hk h]; omega)
    simpa only [q,b,s,Nat.add_assoc] using step
  have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
  have step := right_cap_interior_step 6 (8+r+1)
    (fullRow k R 6) (fullRow k R 7) actual (by omega)
    (by rw [actual_length k R hk h]; omega)
    (by rw [crop]; omega)
    (by rw [crop,Nat.sub_zero,actual_length k R hk h]; omega)
  rw [if_pos (show 6%2=0 from rfl),crop,Nat.sub_zero] at step
  have previous : 8+r+1-1=8+r := by omega
  rw [previous] at step
  have output : (b+p)%10+(a+q)%10=9 := by
    have equation :
        cell (fullRow k R 7) (8+r+1)=(b+p)%10+(a+q)%10 := by
      simpa only [a,b,p,q,cell] using step
    exact equation.symm.trans hnine
  have result := nine_nonzero_pair a b l s p q ab bb lb sb lo0 hi1 output hnonzero
  exact ⟨result.1,result.2.1,hi0.trans result.2.2.1,
    result.2.2.2.symm.trans lo1.symm⟩

private theorem backward_four_five
    (A : Nat → Nat) (r w : Nat) (_hr : r<w)
    (last : A (w-1)=4)
    (step : ∀ i, r≤i → i+1<w → A (i+1)≠0 →
      A i≠0 ∧ A i+A (i+1)=9) :
    ∀ i, r≤i → i<w →
      A i=(if (w-1-i)%2=0 then 4 else 5) := by
  have back : ∀ m, m<w-r →
      A (w-1-m)=(if m%2=0 then 4 else 5) := by
    intro m
    induction m with
    | zero =>
        intro _
        simpa only [Nat.sub_zero,Nat.zero_mod,ite_true] using last
    | succ m ih =>
        intro hm
        have previous := ih (by omega)
        have index : w-1-(m+1)+1=w-1-m := by omega
        have nonzero : A (w-1-(m+1)+1)≠0 := by
          rw [index,previous]
          split <;> omega
        have pair := step (w-1-(m+1)) (by omega) (by omega) nonzero
        rw [index,previous] at pair
        by_cases even : m%2=0
        · have odd : ¬(m+1)%2=0 := by omega
          simp only [if_pos even] at pair
          simp only [show Nat.succ m=m+1 from rfl,if_neg odd]
          omega
        · have next_even : (m+1)%2=0 := by omega
          simp only [if_neg even] at pair
          simp only [show Nat.succ m=m+1 from rfl,if_pos next_even]
          omega
  intro i hri hi
  have bound : w-1-i<w-r := by omega
  have index : w-1-(w-1-i)=i := by omega
  simpa only [index] using back (w-1-i) bound

/-- A supplied suffix of actual phase-seven nines fixes every phase-six
residue from cap index r to the final cap cell. The orientation is measured
from the actual final residue four. No phase-seven outside-zero scan,
phase-eight interval, or spatial period is assumed. -/
theorem returning_phase_seven_nine_suffix_residues
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hr : r<(R 0).length)
    (hrun : ∀ i, r<i → i<(R 0).length →
      cell (fullRow k R 7) (8+i)=9) :
    ∀ i, r≤i → i<(R 0).length →
      cell (fullRow k R 6) (8+i)%9=
        (if ((R 0).length-1-i)%2=0 then 4 else 5) := by
  have terminal : cell (fullRow k R 6) (8+((R 0).length-1))%9=4 := by
    rcases returning_phase_six_last_cap_coefficient k R hk h (by omega) with
      four | thirteen
    · rw [four]
    · rw [thirteen]
  apply backward_four_five
    (fun i => cell (fullRow k R 6) (8+i)%9) r (R 0).length hr terminal
  intro i hri hi hnonzero
  have target : cell (fullRow k R 7) (8+i+1)=9 := by
    simpa only [Nat.add_assoc] using hrun (i+1) (by omega) hi
  have seed : cell (fullRow k R 6) (8+i+1)%9≠0 := by
    simpa only [Nat.add_assoc] using hnonzero
  have pair := returning_phase_seven_nine_nonzero_pair k R hk h i hi target seed
  simpa only [Nat.add_assoc] using And.intro pair.1 pair.2.1

/-- The exact forbidden run is phase-seven complete-row indices
9,10,...,7+width. Width one has an empty run premise; width two has one
target coefficient. Both cases use the same terminal and full-cap proof. -/
theorem returning_phase_seven_nine_cap_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length)
    (hrun : ∀ i, 1≤i → i<(R 0).length →
      cell (fullRow k R 7) (8+i)=9) : False := by
  have profile := returning_phase_seven_nine_suffix_residues k R hk h 0 hw
    (fun i hpos hi => hrun i (by omega) hi)
  by_cases even_width : ((R 0).length-1)%2=0
  · apply returning_full_cap_alternating_residues_impossible k R hk h 4 hw
    intro i hi
    have value := profile i (by omega) hi
    by_cases even : i%2=0
    · have tail_even : ((R 0).length-1-i)%2=0 := by omega
      simp only [if_pos even,if_pos tail_even] at value ⊢
      exact value
    · have tail_odd : ¬((R 0).length-1-i)%2=0 := by omega
      simp only [if_neg even,if_neg tail_odd] at value ⊢
      exact value
  · apply returning_full_cap_alternating_residues_impossible k R hk h 5 hw
    intro i hi
    have value := profile i (by omega) hi
    by_cases even : i%2=0
    · have tail_odd : ¬((R 0).length-1-i)%2=0 := by omega
      simp only [if_pos even,if_neg tail_odd] at value ⊢
      exact value
    · have tail_even : ((R 0).length-1-i)%2=0 := by omega
      simp only [if_neg even,if_pos tail_even] at value ⊢
      exact value

/-- A necessary phase-seven defect for any SAME positive-width return.
This depends on the separately pending full-cap anchored exclusion and
does not prove that no returning cap exists. -/
theorem returning_phase_seven_internal_non_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 0<(R 0).length) :
    ∃ i, 1≤i ∧ i<(R 0).length ∧
      cell (fullRow k R 7) (8+i)≠9 := by
  apply Classical.byContradiction
  intro none
  apply returning_phase_seven_nine_cap_impossible k R hk h hw
  intro i hpos hi
  exact Classical.byContradiction (fun not_nine => none ⟨i,hpos,hi,not_nine⟩)

/-- If a supplied phase-seven interval is already all nine, at least one
necessary defect lies in its omitted prefix or suffix. The supplied run
occupies cap indices r+1 through r+n; its occurrence remains a premise. -/
theorem returning_supplied_nine_interval_exterior_defect
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n →
      cell (fullRow k R 7) (8+r+1+i)=9) :
    ∃ j, 1≤j ∧ j<(R 0).length ∧ (j≤r ∨ r+n<j) ∧
      cell (fullRow k R 7) (8+j)≠9 := by
  obtain ⟨j,hpos,hj,not_nine⟩ :=
    returning_phase_seven_internal_non_nine k R hk h (by omega)
  refine ⟨j,hpos,hj,?_,not_nine⟩
  by_cases left : j≤r
  · exact Or.inl left
  · right
    apply Classical.byContradiction
    intro not_right
    have bound : j-(r+1)<n := by omega
    have index : 8+r+1+(j-(r+1))=8+j := by omega
    have value := hrun (j-(r+1)) bound
    rw [index] at value
    exact not_nine value

end NeutralNineCap.EightBulkPhaseSevenNineDefect

#print axioms NeutralNineCap.EightBulkPhaseSevenNineDefect.returning_phase_seven_nine_nonzero_pair
#print axioms NeutralNineCap.EightBulkPhaseSevenNineDefect.returning_phase_seven_nine_suffix_residues
#print axioms NeutralNineCap.EightBulkPhaseSevenNineDefect.returning_phase_seven_nine_cap_impossible
#print axioms NeutralNineCap.EightBulkPhaseSevenNineDefect.returning_phase_seven_internal_non_nine
#print axioms NeutralNineCap.EightBulkPhaseSevenNineDefect.returning_supplied_nine_interval_exterior_defect
