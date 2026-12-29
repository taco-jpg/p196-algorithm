import P196.NeutralNineCap.EightBulkRotation
import P196.Foundations.LychrelDigitSums

/-! A finite original-row control for the eight-versus-nine margin guard.
Both admissible rows have the same displayed gap data, the same actual
eight-cell E8 collar and all fifteen displayed source coefficients.
Their actual reverse carries just outside that window differ.
No next-collar, physical cycle or all-horizon family is asserted. -/
namespace NeutralNineCap.EightBulkObservedCarryBoundaryControl

open DecimalDigits FoldedDecimal
open NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def controlGap : List Nat := [13,11,5,7,4,10,7]

private def half (b : Bool) : List Nat :=
  List.replicate 8 6 ++ controlGap ++ List.replicate 8 12 ++
    [if b then 18 else 0]

private def row (b : Bool) (i : Nat) : Nat :=
  (half b ++ (half b).reverse).getD i 0

private theorem control_table : ∀ b : Bool,
    0<row b 0 ∧
    (∀ i : Fin 48,row b i.val≤18 ∧ row b i.val=row b (47-i.val)) ∧
    (∀ i : Fin 8,row b i.val=6) ∧
    (∀ i : Fin 8,row b (15+i.val)=12) ∧
    (∀ i : Fin 7,row b (8+i.val)=controlGap.getD i.val 0) ∧
    (∀ i : Fin 8,row b (8+i.val)=(word 23).getD i.val 0) ∧
    carry (row b) 25=(if b then 1 else 0) ∧
    carry (row b) 48=0 := by
  decide +kernel

private theorem control_admissible (b : Bool) :
    Admissible 48 (row b) := by
  have ht := control_table b
  refine ⟨by decide,ht.1,?_,?_,?_⟩
  · intro i hi
    exact (ht.2.1 ⟨i,hi⟩).1
  · intro i hi
    simpa only [Nat.reduceSub] using (ht.2.1 ⟨i,hi⟩).2
  · intro i hi he
    omega

/-- This is an actual full-row ambiguity, not an independently chosen
carry assignment. Selected cut a=8, gap length7, margins8, collar
start j=8 and phase23 are shared. The displayed source positions
are8,...,22; the incoming reverse carry at23 is carry q (48-23).
Even the full rows' global overflows are both0. -/
theorem eight_right_margin_does_not_determine_reverse_inlet :
    ∃ q0 q1 : Nat→Nat,
      Admissible 48 q0 ∧ Admissible 48 q1 ∧
      (∀ i,i<23→q0 i=q1 i) ∧
      (∀ i,i<8→q0 i=6) ∧
      (∀ i,i<7→q0 (8+i)=controlGap.getD i 0) ∧
      (∀ i,15≤i→i<23→q0 i=12) ∧
      (∀ i,i<8→q0 (8+i)=(word 23).getD i 0) ∧
      carry q0 48=0 ∧ carry q1 48=0 ∧
      carry q0 (48-23)=0 ∧ carry q1 (48-23)=1 := by
  obtain ⟨_,_,hl0,hr0,hg0,hw0,hc0,ho0⟩ := control_table false
  obtain ⟨_,_,hl1,hr1,hg1,_,hc1,ho1⟩ := control_table true
  have hshared : ∀ i,i<23→row false i=row true i := by
    intro i hi
    by_cases hleft : i<8
    · exact (hl0 ⟨i,hleft⟩).trans (hl1 ⟨i,hleft⟩).symm
    by_cases hmid : i<15
    · have hidx : 8+(i-8)=i := by omega
      have hs := (hg0 ⟨i-8,by omega⟩).trans (hg1 ⟨i-8,by omega⟩).symm
      simpa only [hidx] using hs
    · have hidx : 15+(i-15)=i := by omega
      have hs := (hr0 ⟨i-15,by omega⟩).trans (hr1 ⟨i-15,by omega⟩).symm
      simpa only [hidx] using hs
  refine ⟨row false,row true,control_admissible false,
    control_admissible true,hshared,?_,?_,?_,?_,ho0,ho1,?_,?_⟩
  · intro i hi
    exact hl0 ⟨i,hi⟩
  · intro i hi
    exact hg0 ⟨i,hi⟩
  · intro i hlo hhi
    have hidx : 15+(i-15)=i := by omega
    simpa only [hidx] using hr0 ⟨i-15,by omega⟩
  · intro i hi
    exact hw0 ⟨i,hi⟩
  · simpa only [Nat.reduceSub] using hc0
  · simpa only [Nat.reduceSub] using hc1

end NeutralNineCap.EightBulkObservedCarryBoundaryControl
