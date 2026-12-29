import P196.W20ScalarT240.Terminal37HighFourthFutureActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal33HighRefined
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal33TwoElevenFifth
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

private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+34)-1=base+33 ∧ (base+33+1)%240=base+34 ∧
    (base+34+1)%240=base+35 ∧ base+33<240 ∧ base+34<240 ∧
    clock ((base+34)-1)=0 ∧ advance ((base+34)-1)≠1 ∧
    clock (base+34)=1 ∧ advance (base+34)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_exit_zero (l : Nat) (hl : l≤1) : (norm [1,3,5,2,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase34_five_column_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q34 : (rows.getD (base+34) []).take 5=[1,3,5,2,9])
    (cut34 : highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5=1)
    (cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=1) : False := by
  have hw := caps_width_five width rows hc
  obtain ⟨prev,next33,next34,lt33,lt34,clockA,advanceA,clockB,advanceB⟩ :=
    shifted_phases base hb
  have edgeA0 := actual_edge width rows hc (base+33) lt33
  have edgeA : edgeB width ((base+34)-1) (rows.getD (base+33) [])
      (rows.getD (base+34) [])=true := by simpa only [prev,next33] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+34) lt34
  have edgeB' : edgeB width (base+34) (rows.getD (base+34) [])
      (rows.getD (base+35) [])=true := by simpa only [next34] using edgeB0
  have lo : lowCarryAt (rows.getD (base+34) [])
      (leftLow (base+34) (cut (base+34))) 5=0 := by
    change (norm ((rows.getD (base+34) []).take 5)
      (leftLow (base+34) (cut (base+34)))).2=0
    rw [q34]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+34) _ _ edgeB'
  have value34 : (rows.getD (base+34) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q34
  have prevB : highDigitAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4=0 := by
    rw [highDigitAt_eq _ _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+34) []).getD 4 0+
      highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5)%10=0
    rw [value34,cut34]
  have nextCut : highCarryAt (rows.getD (base+35) [])
      (scalarCarry ((base+34+1)%240)) 5=1 := by simpa only [next34] using cut35
  exact ShiftedColumnTrap.shifted_no_trap width (base+34)
    (rows.getD (base+33) []) (rows.getD (base+34) []) (rows.getD (base+35) [])
    edgeA edgeB' clockA advanceA clockB advanceB 5 (by decide) hw lo cut34 nextCut prevB

private theorem nine_rows : ∀ b c d : Fin 2,
    row34 ⟨9,by decide⟩ ⟨0,by decide⟩=[1,3,5,2,9] ∧
    row35 ⟨9,by decide⟩ ⟨0,by decide⟩ b=[6,4,8,7,11+b.val] ∧
    row36 ⟨9,by decide⟩ ⟨0,by decide⟩ b c=[13,8,16,15,2+2*b.val+c.val] ∧
    row37 ⟨9,by decide⟩ ⟨0,by decide⟩ b c d=[12,15,13,8+2*b.val+c.val] := by
  decide +kernel

private theorem four_rows : ∀ b c d : Fin 2,
    row34 ⟨4,by decide⟩ ⟨0,by decide⟩=[1,3,5,2,9] ∧
    row35 ⟨4,by decide⟩ ⟨0,by decide⟩ b=[6,4,8,7,11+b.val] ∧
    row36 ⟨4,by decide⟩ ⟨0,by decide⟩ b c=[13,8,16,15,2+2*b.val+c.val] ∧
    row37 ⟨4,by decide⟩ ⟨0,by decide⟩ b c d=[12,15,13,8+2*b.val+c.val] := by
  decide +kernel

private theorem ten_future_values (a k x e : Nat)
    (p : Terminal37HighFourthFuture.Selected 10 a k x e) : x∈[4,5,6] := by
  rcases p.2 with ⟨_,_,rfl⟩ | ⟨_,_,h⟩ | ⟨bad,_,_⟩ | ⟨bad,_,_,_⟩
  · simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with rfl | rfl <;> simp
  · omega
  · omega

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ w : Fin 19, ∃ a b c d e : Fin 2,
    Terminal33TwoElevenFifth.ActualProfile rows base w a b c d e
  future : ∃ z : Fin 19, ∃ A B C D E k : Fin 2,
    Terminal37HighFourthFuture.ActualProfile rows base z A B C D E k
  q33 : (rows.getD (base+33) []).take 4=[10,1,2,11]
  fifth33 : (rows.getD (base+33) []).getD 4 0∈[4,9]
  q34 : (rows.getD (base+34) []).take 5=[1,3,5,2,9]
  q35 : (rows.getD (base+35) []).take 5=[6,4,8,7,12]
  q36 : (rows.getD (base+36) []).take 5=[13,8,16,15,4]
  q37 : (rows.getD (base+37) []).take 4=[12,15,13,10]
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5=0
  cut34 : highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5=1
  cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=0
  cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1
  cut43 : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1
  q41 : (rows.getD (base+41) []).take 2=[2,4]
  third41 : (rows.getD (base+41) []).getD 2 0∈[4,5,6]

theorem caps_phase33_high_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    RefinedProfile rows base := by
  obtain ⟨w,a,b,c,d,e,p⟩ :=
    caps_phase33_two_eleven_fifth_profile width rows hc base hb entry
  obtain ⟨z,A,B,C,D,E,k,f⟩ :=
    Terminal37HighFourthFuture.caps_phase33_high_fourth_future_profile width rows hc base hb entry
  have values := Terminal37HighFourthFuture.caps_phase33_two_eleven_fifth_refined_values
    width rows hc base hb entry
  have cases : w.val=4 ∨ w.val=9 := by
    simpa only [←p.wval,List.mem_cons,List.not_mem_nil,or_false] using values
  have a0 : a.val=0 := by
    rcases p.selected.1 with ⟨_,h⟩ | ⟨h,_⟩ | ⟨_,h⟩
    · exact h
    · rcases cases with h4 | h9 <;> omega
    · exact h
  have ae : a=(⟨0,by decide⟩:Fin 2) := Fin.ext a0
  have nr : row34 w a=[1,3,5,2,9] ∧
      row35 w a b=[6,4,8,7,11+b.val] ∧
      row36 w a b c=[13,8,16,15,2+2*b.val+c.val] ∧
      row37 w a b c d=[12,15,13,8+2*b.val+c.val] := by
    rcases cases with h4 | h9
    · have we : w=(⟨4,by decide⟩:Fin 19) := Fin.ext h4
      simpa only [we,ae] using four_rows b c d
    · have we : w=(⟨9,by decide⟩:Fin 19) := Fin.ext h9
      simpa only [we,ae] using nine_rows b c d
  have q34 := p.q34.trans nr.1
  have q35 := p.q35.trans nr.2.1
  have q36 := p.q36.trans nr.2.2.1
  have q37 := p.q37.trans nr.2.2.2
  have fourth := take_value _ _ 4 3 (by decide) q37
  change (rows.getD (base+37) []).getD 3 0=8+2*b.val+c.val at fourth
  have zp := (Terminal37HighFourthFuture.source_ports _ _ _ _ _ f.selected).1
  have physicalZ : (rows.getD (base+37) []).getD 3 0∈[10,11] := by
    simpa only [f.zval] using zp
  have b1 : b.val=1 := by
    have bb := b.isLt
    have cb := c.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at physicalZ
    omega
  have c0 : c.val=0 := by
    have cb := c.isLt
    have cases : c.val=0 ∨ c.val=1 := by omega
    rcases cases with cz | co
    · exact cz
    · exact False.elim (caps_phase34_five_column_trap width rows hc base hb q34
        (p.bcut.symm.trans b1) (p.ccut.symm.trans co))
  have z10 : z.val=10 :=
    f.zval.trans (by simpa only [b1,c0] using fourth)
  have specialized : Terminal37HighFourthFuture.Selected 10 A.val k.val
      ((Terminal37HighFourthFuture.row41 z A B C D).getD 2 0) E.val := by
    simpa only [z10] using f.selected
  have small := ten_future_values _ _ _ _ specialized
  have t41 := take_value _ _ 3 2 (by decide) f.q41
  have ko := (Terminal37HighFourthFuture.source_ports _ _ _ _ _ f.selected).2
  exact {
    prior := ⟨w,a,b,c,d,e,p⟩
    future := ⟨z,A,B,C,D,E,k,f⟩
    q33 := entry
    fifth33 := values
    q34 := q34
    q35 := by simpa only [b1] using q35
    q36 := by simpa only [b1,c0] using q36
    q37 := by simpa only [b1,c0] using q37
    cut33 := p.acut.symm.trans a0
    cut34 := p.bcut.symm.trans b1
    cut35 := p.ccut.symm.trans c0
    cut39 := f.late.kcut39.symm.trans ko
    cut43 := f.late.kcut43.symm.trans ko
    q41 := by simpa only [ko] using f.late.q41
    third41 := by simpa only [←t41] using small }

theorem caps_phase33_high_refined_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+37) []).take 4=[12,15,13,10] ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5=0 ∧
    (rows.getD (base+41) []).getD 2 0∈[4,5,6] := by
  have p := caps_phase33_high_refined_profile width rows hc base hb entry
  exact ⟨p.q37,p.cut35,p.third41⟩

#print axioms caps_phase34_five_column_trap
#print axioms caps_phase33_high_refined_profile
#print axioms caps_phase33_high_refined_ports
end W20ScalarT240.Terminal33HighRefined
