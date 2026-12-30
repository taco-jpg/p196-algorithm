import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.WidthFour
import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal45NineSevenFourClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem select45 : ∀ q∈PrefixWindow45.domain45,
    q.take 3=[9,7,4] → q=[9,7,4,4] := by
  decide +kernel
private theorem select46 : ∀ q∈PrefixWindow45.domain46,
    q.take 3=[9,15,8] → q=[9,15,8,9] := by
  decide +kernel
private theorem select47 : ∀ q∈PrefixWindow45.domain47,
    q.take 3=[13,5,14] → q=[13,5,14,18] := by
  decide +kernel
private theorem select48 : ∀ q∈PrefixWindow45.domain48,
    q.take 3=[7,12,9] → q=[7,12,9,18] := by
  decide +kernel

private theorem step45 : ∀ a : Fin 2,
    (step 45 [9,7,4,4] a.val).take 4=[9,15,8,8+a.val] := by
  decide +kernel
private theorem step46 : ∀ b : Fin 2,
    (step 46 [9,15,8,9] b.val).take 4=[13,5,14,17+b.val] := by
  decide +kernel
private theorem step47 : ∀ c : Fin 2,
    (step 47 [13,5,14,18] c.val).take 4=[7,12,9,17+c.val] := by
  decide +kernel

private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+46)-1=base+45 ∧ (base+45+1)%240=base+46 ∧
    (base+46+1)%240=base+47 ∧ base+45<240 ∧ base+46<240 ∧
    clock ((base+46)-1)=0 ∧ advance ((base+46)-1)≠1 ∧
    clock (base+46)=1 ∧ advance (base+46)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_exit_zero (l : Nat) (hl : l≤1) :
    (norm [9,15,8,9] l).2=0 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase46_four_column_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q46 : (rows.getD (base+46) []).take 4=[9,15,8,9])
    (cut46 : highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 4=1)
    (cut47 : highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 4=1) :
    False := by
  have hw : 4≤width := caps_width_four width rows hc
  obtain ⟨prev,next45,next46,lt45,lt46,clockA,advanceA,clockB,advanceB⟩ :=
    shifted_phases base hb
  have edgeA0 := actual_edge width rows hc (base+45) lt45
  have edgeA : edgeB width ((base+46)-1) (rows.getD (base+45) [])
      (rows.getD (base+46) [])=true := by
    simpa only [prev,next45] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+46) lt46
  have edgeB' : edgeB width (base+46) (rows.getD (base+46) [])
      (rows.getD (base+47) [])=true := by
    simpa only [next46] using edgeB0
  have lo : lowCarryAt (rows.getD (base+46) [])
      (leftLow (base+46) (cut (base+46))) 4=0 := by
    change (norm ((rows.getD (base+46) []).take 4)
      (leftLow (base+46) (cut (base+46)))).2=0
    rw [q46]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+46) _ _ edgeB'
  have value46 : (rows.getD (base+46) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q46
  have prevB : highDigitAt (rows.getD (base+46) []) (scalarCarry (base+46)) 3=0 := by
    rw [highDigitAt_eq _ _ 3 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+46) []).getD 3 0+
      highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 4)%10=0
    rw [value46,cut46]
  have nextCut : highCarryAt (rows.getD (base+47) [])
      (scalarCarry ((base+46+1)%240)) 4=1 := by
    simpa only [next46] using cut47
  exact ShiftedColumnTrap.shifted_no_trap width (base+46)
    (rows.getD (base+45) []) (rows.getD (base+46) []) (rows.getD (base+47) [])
    edgeA edgeB' clockA advanceA clockB advanceB 4 (by decide) hw lo cut46 nextCut prevB

theorem caps_phase45_nine_seven_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+45) []).take 3=[9,7,4]) : False := by
  have hw4 : 4≤width := caps_width_four width rows hc
  have windows := PrefixWindow45.caps_offset_profile width rows hw4 hc base hb
  have prefix45 : ((rows.getD (base+45) []).take 4).take 3=[9,7,4] := by
    simpa only [List.take_take] using entry
  have q45 := select45 _ windows.phase45 prefix45
  obtain ⟨a,acut,out45⟩ := caps_forward_prefix width rows hc base hb
    45 (by decide) 4 (by decide) hw4 4 (by decide)
  have q46raw : (rows.getD (base+46) []).take 4=[9,15,8,8+a.val] := by
    change (rows.getD (base+46) []).take 4=
      (step 45 ((rows.getD (base+45) []).take 4) a.val).take 4 at out45
    rw [q45,step45] at out45
    exact out45
  have prefix46 : ((rows.getD (base+46) []).take 4).take 3=[9,15,8] := by
    rw [q46raw]
    rfl
  have q46 := select46 _ windows.phase46 prefix46
  obtain ⟨b,bcut,out46⟩ := caps_forward_prefix width rows hc base hb
    46 (by decide) 4 (by decide) hw4 4 (by decide)
  have q47raw : (rows.getD (base+47) []).take 4=[13,5,14,17+b.val] := by
    change (rows.getD (base+47) []).take 4=
      (step 46 ((rows.getD (base+46) []).take 4) b.val).take 4 at out46
    rw [q46,step46] at out46
    exact out46
  have prefix47 : ((rows.getD (base+47) []).take 4).take 3=[13,5,14] := by
    rw [q47raw]
    rfl
  have q47 := select47 _ windows.phase47 prefix47
  have b1 : b.val=1 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) (q47raw.symm.trans q47)
    change 17+b.val=18 at h
    omega
  obtain ⟨c,ccut,out47⟩ := caps_forward_prefix width rows hc base hb
    47 (by decide) 4 (by decide) hw4 4 (by decide)
  have q48raw : (rows.getD (base+48) []).take 4=[7,12,9,17+c.val] := by
    change (rows.getD (base+48) []).take 4=
      (step 47 ((rows.getD (base+47) []).take 4) c.val).take 4 at out47
    rw [q47,step47] at out47
    exact out47
  have prefix48 : ((rows.getD (base+48) []).take 4).take 3=[7,12,9] := by
    rw [q48raw]
    rfl
  have q48 := select48 _ windows.phase48 prefix48
  have c1 : c.val=1 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) (q48raw.symm.trans q48)
    change 17+c.val=18 at h
    omega
  exact caps_phase46_four_column_trap width rows hc base hb q46
    (bcut.symm.trans b1) (ccut.symm.trans c1)

#print axioms caps_phase46_four_column_trap
#print axioms caps_phase45_nine_seven_four_excluded
end W20ScalarT240.Terminal45NineSevenFourClosed
