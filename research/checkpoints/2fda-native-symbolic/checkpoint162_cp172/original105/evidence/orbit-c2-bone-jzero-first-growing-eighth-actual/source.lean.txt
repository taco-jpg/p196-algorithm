import P196.Actual196C2BOneJZeroCaseOneGrowingHistory
import P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling

/-!
Attach the first-growing eighth restriction to the SAME actual earlier
history and the three supplied subsequent growing steps. The complete old
history and every subsequent canonical witness, width, mode and map remain.
This is a selected-frame theorem, not an unattached FirstHit consequence.
The private prefix utility is copied exactly from the earlier ce7b source;
it has zero separate helper credit.
-/
namespace Actual196C2BOneJZeroFirstGrowingEighthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem six_prefix_fields
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 6 = [a,b,c,d,e,f]) :
    q 0=a ∧ q 1=b ∧ q 2=c ∧ q 3=d ∧ q 4=e ∧ q 5=f := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=d at h3
  change q 4=e at h4
  change q 5=f at h5
  exact ⟨h0,h1,h2,h3,h4,h5⟩

structure FirstGrowingActualFrame
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop where
  previous : EighteenThirteenFiveGrowingEarlierHistory t L v e
  a_actual : Canonical (orbit 196 (t+1)) a N
  p_actual : Canonical (orbit 196 (t+2)) p M
  c_actual : Canonical (orbit 196 (t+3)) c V
  width_EA : L+1=N
  width_AP : N+1=M
  width_PC : M+1=V
  next_EA : nextWidth (columnSum e L) L=N
  next_AP : nextWidth (columnSum a N) N=M
  next_PC : nextWidth (columnSum p M) M=V
  mode_E : DecimalDigits.carry (columnSum e L) L=1
  mode_A : DecimalDigits.carry (columnSum a N) N=1
  mode_P : DecimalDigits.carry (columnSum p M) M=1
  map_EA : ∀ j, j<N → nextColumns (columnSum e L) L j=columnSum a N j
  map_AP : ∀ j, j<M → nextColumns (columnSum a N) N j=columnSum p M j
  map_PC : ∀ j, j<V → nextColumns (columnSum p M) M j=columnSum c V j
  prefix_A : wordPrefix (columnSum a N) 6=[9,13,9,9,14,6+v]
  prefix_P : wordPrefix (columnSum p M) 6=[10,3,4,0,5,11+v]
  prefix_C : wordPrefix (columnSum c V) 6=[1,4,7,4,5,7+v]
  back_C_six : DecimalDigits.carry (columnSum c V) (V-6)=1

def FirstGrowingActualEighthHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualFrame t L N M V v e a p c ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)

theorem refine_first_growing_actual_eighth_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (input : FirstGrowingActualFrame t L N M V v e a p c) :
    FirstGrowingActualEighthHistory t L N M V v e a p c := by
  obtain ⟨he,hL,hv,hpe,_ht,f,g,h,i,hF,hG,hH,hI,
    hiLow,hhLow,hgLow,hiBack,hhBack,hgBack,hfBack,hiRange⟩ := input.previous
  have hf := hF.1
  have hh := hH.1
  have hg := hG.1
  have hi := hI.1
  have hpf := hF.2.2.2.2.2
  have hpa := input.prefix_A
  have hpp := input.prefix_P
  obtain ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩ :=
    six_prefix_fields (columnSum f L) 9 6 12 11 14 (7+v) hpf
  obtain ⟨he0,he1,he2,he3,he4,he5⟩ :=
    six_prefix_fields (columnSum e L) 18 13 5 4 9 (16+v) hpe
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5⟩ :=
    six_prefix_fields (columnSum a N) 9 13 9 9 14 (6+v) hpa
  obtain ⟨hp0,hp1,hp2,hp3,hp4,hp5⟩ :=
    six_prefix_fields (columnSum p M) 10 3 4 0 5 (11+v) hpp
  have hfLow5 : DecimalDigits.carry (columnSum f L) 5=1 := by
    simp only [DecimalDigits.carry,hf0,hf1,hf2,hf3,hf4,
      Nat.reduceAdd,Nat.reduceDiv]
  have heLow5 : DecimalDigits.carry (columnSum e L) 5=0 := by
    simp only [DecimalDigits.carry,he0,he1,he2,he3,he4,
      Nat.reduceAdd,Nat.reduceDiv]
  have haLow5 : DecimalDigits.carry (columnSum a N) 5=1 := by
    simp only [DecimalDigits.carry,ha0,ha1,ha2,ha3,ha4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hpLow5 : DecimalDigits.carry (columnSum p M) 5=0 := by
    simp only [DecimalDigits.carry,hp0,hp1,hp2,hp3,hp4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hfLow6 : DecimalDigits.carry (columnSum f L) 6=0 := by
    change (columnSum f L 5+DecimalDigits.carry (columnSum f L) 5)/10=0
    rw [hf5,hfLow5]
    omega
  have heLow6 : DecimalDigits.carry (columnSum e L) 6=1 := by
    change (columnSum e L 5+DecimalDigits.carry (columnSum e L) 5)/10=1
    rw [he5,heLow5]
    omega
  have haLow6 : DecimalDigits.carry (columnSum a N) 6=0 := by
    change (columnSum a N 5+DecimalDigits.carry (columnSum a N) 5)/10=0
    rw [ha5,haLow5]
    omega
  have hpLow6 : DecimalDigits.carry (columnSum p M) 6=1 := by
    change (columnSum p M 5+DecimalDigits.carry (columnSum p M) 5)/10=1
    rw [hp5,hpLow5]
    omega
  have frame : FirstGrowingEighthFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) := {
    width := hL
    width_EA := input.width_EA
    width_AP := input.width_AP
    width_PC := input.width_PC
    bit := hv
    admissible_I := canonical_admissible _ _ _ hi
    admissible_H := canonical_admissible _ _ _ hh
    admissible_G := canonical_admissible _ _ _ hg
    admissible_F := canonical_admissible _ _ _ hf
    admissible_E := canonical_admissible _ _ _ he
    admissible_A := canonical_admissible _ _ _ input.a_actual
    admissible_P := canonical_admissible _ _ _ input.p_actual
    admissible_C := canonical_admissible _ _ _ input.c_actual
    mode_I := hI.2.2.2.1
    mode_H := hH.2.2.2.1
    mode_G := hG.2.2.2.1
    mode_F := hF.2.2.2.1
    mode_E := input.mode_E
    mode_A := input.mode_A
    mode_P := input.mode_P
    map_IH := hI.2.2.1
    map_HG := hH.2.2.1
    map_GF := hG.2.2.1
    map_FE := hF.2.2.1
    map_EA := input.map_EA
    map_AP := input.map_AP
    map_PC := input.map_PC
    low_I_six := hiLow
    low_H_six := hhLow
    low_G_six := hgLow
    low_F_six := hfLow6
    low_E_six := heLow6
    low_A_six := haLow6
    low_P_six := hpLow6
    back_I_six := hiBack
    back_H_six := hhBack
    back_G_six := hgBack
    back_F_six := hfBack
    back_C_six := input.back_C_six
    previous_E := he5
    previous_A := ha5
    previous_P := hp5
    i_six_lower := hiRange.1
    i_six_upper := hiRange.2 }
  exact ⟨input,f,g,h,i,hF,hG,hH,hI,
    first_growing_eighth_from_same_maps L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) frame⟩

theorem first_growing_actual_eighth_preserves_frame
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualEighthHistory t L N M V v e a p c) :
    FirstGrowingActualFrame t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_actual_eighth_history
#print axioms first_growing_actual_eighth_preserves_frame

end Actual196C2BOneJZeroFirstGrowingEighthActual
