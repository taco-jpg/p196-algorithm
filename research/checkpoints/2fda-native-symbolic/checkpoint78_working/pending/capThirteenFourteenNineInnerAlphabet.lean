import P196.NeutralNineCap.EightBulkThirteenFourteenNineInnerCarry
import P196.NeutralNineCap.EightBulkNineInnerActualOpening

/-! The eight inner coefficients belong to the same original F18 witness.
The entire earlier profile remains a conjunct, including crop7/crop15 and
their actual reverse inlets. The carry-zero alternative is retained. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineInnerAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def InnerOptions (R : Nat → List Nat) (T : List Nat) : Prop :=
  exitCarry T 1=0 ∨
    ∃ S D P4 U5 V : List Nat, ∃ s : Nat,
      T=S++[9] ∧ exitCarry S 1=1 ∧ S=V++[s] ∧
      (s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18) ∧
      word 3++R 3=D++[9,18,10,1,1,9,14,10,5,2,5,5] ∧ exitCarry D 0=0 ∧
      word 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] ∧
      word 5++R 5=U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2] ∧
      exitCarry U5 0=1 ∧ EightBulkNineInnerActualOpening.InnerWindows S D P4 U5

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNineInnerCarry.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9] ∧ InnerOptions R T

theorem returning_full_fourteen_fourteen_nine_inner_alphabet
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprofile⟩ :=
    EightBulkThirteenFourteenNineInnerCarry.returning_full_fourteen_fourteen_nine_inner_carry
      k R hk h P hroot hzero
  have hprior : EightBulkThirteenFourteenNineCarryOne.RootProfile R Q := hprofile.1.1
  have hbase : EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q := hprior.1.1
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q := hbase.1.1
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hfullQ : word 0++R 0=Q++[13,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hQb : bounded Q := fun x hx => hOpen.source_bounded 0 (by decide) x (by
    change x∈word 0++R 0
    rw [hfullQ]
    exact List.mem_append_left _ hx)
  obtain ⟨T,hQsplit,hoptions⟩ := hprofile.2
  have hTb : bounded T := fun x hx => hQb x (by
    rw [hQsplit]
    exact List.mem_append_left [9] hx)
  have hnew : InnerOptions R T := by
    rcases hoptions with h0|⟨S,D,_P7,_P8,hT,hSone,h3,hDzero,_h7,_hcrop,_h8,hprefix⟩
    · exact Or.inl h0
    · have hSb : bounded S := fun x hx => hTb x (by
        rw [hT]
        exact List.mem_append_left [9] hx)
      obtain ⟨P4,U5,_U6,_U7,_U8,_V9,c4,_A,_B,_a,
        hc4,_hbc4,h4cut,h5cut,hU5one,_hA,_h6p,_h7p,_hP7,
        _hB,_hB9,_hB16,_hP8,_hcropInner,_ha,_h9p,_hOptions,_h9one⟩ := hprefix
      change c4=exitCarry P4 1 at hc4
      change exitCarry U5 0=1 at hU5one
      have h4 : word 4++R 4=P4++[9,17,1,3,3,9,9,1,11,4,10,10] := by
        simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h4cut
      have h5 : word 5++R 5=U5++[7+exitCarry P4 1,9,4,6,12,18,10,3,6,5,2] := by
        simpa only [hc4,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5cut
      obtain ⟨W,Y,N,_Q7,hWindow,_hWzero,hAligned,_hYzero,hNwindow,_hNcarry,
        hrow1,hrow2,hrow3,_hrow7,_hcarry7⟩ := hcorrelated.1
      have hWb : bounded W := fun x hx => hOpen.source_bounded 1 (by decide) x (by
        change x∈word 1++R 1
        rw [hrow1]
        exact List.mem_append_left _ hx)
      have hYb : bounded Y := fun x hx => hOpen.source_bounded 2 (by decide) x (by
        change x∈word 2++R 2
        rw [hrow2]
        exact List.mem_append_left _ hx)
      have hQcarry : exitCarry Q 1=1 := by
        simp only [hQsplit,hT,exit_append,exitCarry,hSone,Nat.reduceAdd,Nat.reduceDiv]
      have hWrow : W=window ((S++[9])++[9]) 1 1 [4] [9] [] := by
        rw [hQcarry] at hWindow
        simpa only [hQsplit,hT,Nat.reduceAdd] using hWindow
      have hNsplit : N=D++[9,18] := by
        have he : N++[10,1,1,9,14,10,5,2,5,5]=
            (D++[9,18])++[10,1,1,9,14,10,5,2,5,5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using
            hrow3.symm.trans h3
        exact List.append_cancel_right he
      have hDb : bounded D := fun x hx => hOpen.source_bounded 3 (by decide) x (by
        change x∈word 3++R 3
        rw [h3]
        exact List.mem_append_left _ hx)
      have hP4b : bounded P4 := fun x hx => hOpen.source_bounded 4 (by decide) x (by
        change x∈word 4++R 4
        rw [h4]
        exact List.mem_append_left _ hx)
      have hU5b : bounded U5 := fun x hx => hOpen.source_bounded 5 (by decide) x (by
        change x∈word 5++R 5
        rw [h5]
        exact List.mem_append_left _ hx)
      have hInner := EightBulkNineInnerActualOpening.nine_inner_actual_windows
        X C (fun _ => 9) hOpen S W Y N D P4 U5 hSone hWb hYb hWrow hAligned hNwindow
        hNsplit (by rfl) (by rfl) (by rfl) h3 hDzero h4 h5
      obtain ⟨V,s,hSsplit,hs⟩ := EightBulkNineInnerActualOpening.nine_inner_actual_predecessors
        S D P4 U5 hInner hSb hDb hP4b hU5b hSone hDzero hU5one
      exact Or.inr ⟨S,D,P4,U5,V,s,hT,hSone,hSsplit,hs,h3,hDzero,h4,h5,hU5one,hInner⟩
  exact ⟨Q,hP,hprofile,T,hQsplit,hnew⟩

theorem returning_cap_fourteen_fourteen_nine_inner_alphabet
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_inner_alphabet k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_inner_alphabet
#print axioms returning_cap_fourteen_fourteen_nine_inner_alphabet
end NeutralNineCap.EightBulkThirteenFourteenNineInnerAlphabet
