import P196.W20ScalarT240.Terminal17ReturnSevenIncomingAlgebra
import P196.W20ScalarT240.Terminal17EightTenNinthReturnActual
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal17ReturnSevenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤21) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    base+20-1=base+19 ∧ (base+19+1)%240=base+20 ∧
    (base+20+1)%240=base+21 ∧
    clock (base+20-1)=0 ∧ advance (base+20-1)≠1 ∧
    clock (base+20)=1 ∧ advance (base+20)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

theorem caps_phase20_ninth_low_dead_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (q19 : (rows.getD (base+19) []).take 9=[6,7,9,11,12,8,13,10,9])
    (q20 : (rows.getD (base+20) []).take 9=[12,15,9,3,5,18,7,1,9])
    (h19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=0)
    (h20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9=0)
    (h21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8=0) : False := by
  obtain ⟨prev,next19,next20,clockA,advanceA,clockB,advanceB⟩ := moving_phases base hb
  have raw19 := actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide))
  have edgeA : edgeB width (base+20-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    simpa only [prev,next19] using raw19
  have raw20 := actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide))
  have edgeB' : edgeB width (base+20) (rows.getD (base+20) [])
      (rows.getD (base+21) [])=true := by
    simpa only [next20] using raw20
  have lowA : lowCarryAt (rows.getD (base+19) [])
      (leftLow (base+19) (cut (base+19))) 9=1 := by
    change (norm ((rows.getD (base+19) []).take 9)
      (leftLow (base+19) (cut (base+19)))).2=1
    rw [q19]
    exact low19_exit _ (leftLow_le_one _ _)
  have lowB : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 9=0 := by
    change (norm ((rows.getD (base+20) []).take 9)
      (leftLow (base+20) (cut (base+20)))).2=0
    rw [q20]
    exact low20_exit _ (leftLow_le_one _ _)
  have ports20 := edge_ports width (base+20) _ _ edgeB'
  have value20 : (rows.getD (base+20) []).getD 8 0=9 :=
    take_value _ _ 9 8 (by decide) q20
  have prevB : highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 8=9 := by
    rw [highDigitAt_eq _ _ 8
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide : 8<9) hw9)]
    change ((rows.getD (base+20) []).getD 8 0+
      highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 9)%10=9
    rw [value20,h20]
  exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edgeA edgeB' clockA advanceA clockB advanceB 9 (by decide) hw9
    (by simpa only [prev] using lowA) (by simpa only [prev] using h19)
    lowB h20 (by simpa only [next20] using h21) prevB

structure RefinedProfile (rows : List (List Nat)) (base : Nat)
    (n : Fin 3) (a b c d e f g h : Fin 2) : Prop where
  prior : Terminal17EightTenNinthReturn.ActualProfile rows base n a b c d e f g h
  nval : n.val=1
  source_cut : a.val=1
  correlation : e.val+c.val=1
  target_value : (rows.getD (base+21) []).getD 7 0=9+c.val
  q17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,17]
  q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9+c.val]

theorem caps_phase17_return_seven_refine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (n : Fin 3) (a b c d e f g h : Fin 2)
    (prior : Terminal17EightTenNinthReturn.ActualProfile rows base n a b c d e f g h)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    RefinedProfile rows base n a b c d e f g h := by
  have entry21 : (rows.getD (base+21) []).take 7=[9,5,13,8,14,16,8] := by
    rcases prior.selected with eight | nine
    · simpa only [List.take_take] using eight.1
    · have zero25 : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0] := by
        simpa only [List.take_take] using nine.2
      have value := take_value _ _ 6 5 (by decide) zero25
      change (rows.getD (base+25) []).getD 5 0=0 at value
      exact False.elim ((by decide : (0 : Nat)≠7) (value.symm.trans hsix25))
  have value21 := take_value _ _ 8 6 (by decide) prior.q21
  have eight_value : (rows.getD (base+21) []).getD 6 0=8 :=
    take_value _ _ 7 6 (by decide) entry21
  have early := early_certificate n a b c d (value21.symm.trans eight_value)
  let x : Fin 19 := ⟨(row21 n a b c d).getD 7 0,
    Nat.lt_of_le_of_lt early.1 (by decide : 11<19)⟩
  have same21 : Terminal17EightTenNinthReturn.row21 n a b c d=
      [9,5,13,8,14,16,8,x.val] := early.2.1
  have q21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,x.val] :=
    prior.q21.trans same21
  have q22 : (rows.getD (base+22) []).take 8=Terminal21EightReturnCarry.row22 x e := by
    simpa only [Terminal17EightTenNinthReturn.row22,same21,Terminal21EightReturnCarry.row22]
      using prior.q22
  have same22 : Terminal17EightTenNinthReturn.row22 n a b c d e=
      Terminal21EightReturnCarry.row22 x e := prior.q22.symm.trans q22
  have q23 : (rows.getD (base+23) []).take 8=Terminal21EightReturnCarry.row23 x e f := by
    simpa only [Terminal17EightTenNinthReturn.row23,same22,Terminal21EightReturnCarry.row23]
      using prior.q23
  have same23 : Terminal17EightTenNinthReturn.row23 n a b c d e f=
      Terminal21EightReturnCarry.row23 x e f := prior.q23.symm.trans q23
  have q24 : (rows.getD (base+24) []).take 8=Terminal21EightReturnCarry.row24 x e f g := by
    simpa only [Terminal17EightTenNinthReturn.row24,same23,Terminal21EightReturnCarry.row24]
      using prior.q24
  have same24 : Terminal17EightTenNinthReturn.row24 n a b c d e f g=
      Terminal21EightReturnCarry.row24 x e f g := prior.q24.symm.trans q24
  have q25 : (rows.getD (base+25) []).take 7=Terminal21EightReturnCarry.row25 x e f g h := by
    simpa only [Terminal17EightTenNinthReturn.row25,same24,Terminal21EightReturnCarry.row25]
      using prior.q25
  have seven : (Terminal21EightReturnCarry.row25 x e f g h).getD 5 0=7 :=
    (take_value _ _ 7 5 (by decide) q25).symm.trans hsix25
  have input := input_certificate x e f g h early.1 seven
  have combined := combine n.val a.val c.val d.val e.val
    (row19 n a b) (row20 n a b c) (row21 n a b c d) early input
  rcases combined with good | bad
  · rcases good with ⟨nval,aone,correlation,target⟩
    have xv : x.val=9+c.val := target
    have target_value : (rows.getD (base+21) []).getD 7 0=9+c.val :=
      (take_value _ _ 8 7 (by decide) q21).trans xv
    have source17 : (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,17] := by
      simpa only [nval] using prior.q17
    have target21 : (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,9+c.val] := by
      simpa only [xv] using q21
    exact ⟨prior,nval,aone,correlation,target_value,source17,target21⟩
  · rcases bad with ⟨_nval,_azero,czero,dzero,ezero,row19fixed,row20fixed⟩
    have q19 : (rows.getD (base+19) []).take 9=[6,7,9,11,12,8,13,10,9] :=
      prior.q19.trans row19fixed
    have q20 : (rows.getD (base+20) []).take 9=[12,15,9,3,5,18,7,1,9] :=
      prior.q20.trans row20fixed
    exact False.elim (caps_phase20_ninth_low_dead_excluded width rows hc base hb hw9 q19 q20
      (prior.ccut.symm.trans czero) (prior.dcut.symm.trans dzero) (prior.ecut.symm.trans ezero))

def OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop :=
  Terminal17EightTenNinthReturn.OriginalProfile rows base k11 ∧
  ∃ n : Fin 3, ∃ a b c d e f g h : Fin 2, RefinedProfile rows base n a b c d e f g h

theorem caps_original_seven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal17EightTenNinthReturn.caps_low11_phase13_twelve_six_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  have retained : Terminal17EightTenNinthReturn.OriginalProfile rows base k11 := prior
  obtain ⟨n,a,b,c,d,e,f,g,h,returned⟩ := prior.2
  have refined := caps_phase17_return_seven_refine width rows hc base hb
    (Nat.le_trans (by decide : 9≤11) hw) n a b c d e f g h returned hsix25
  exact ⟨hw,retained,n,a,b,c,d,e,f,g,h,refined⟩

theorem caps_original_seven_incoming_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=7) :
    11≤width ∧ OriginalProfile rows base k11 ∧
    (rows.getD (base+17) []).take 9=[10,7,6,8,16,16,8,10,17] ∧
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 9=1 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 8+
      highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9=1 ∧
    (rows.getD (base+21) []).take 8=[9,5,13,8,14,16,8,
      9+highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 9] := by
  obtain ⟨hw,p⟩ := caps_original_seven_incoming_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth hsix25
  obtain ⟨n,a,b,c,d,e,f,g,h,refined⟩ := p.2
  refine ⟨hw,p,refined.q17,refined.prior.acut.symm.trans refined.source_cut,?_,?_⟩
  · simpa only [refined.prior.ecut,refined.prior.ccut] using refined.correlation
  · simpa only [refined.prior.ccut] using refined.q21

#print axioms caps_phase20_ninth_low_dead_excluded
#print axioms caps_phase17_return_seven_refine
#print axioms caps_original_seven_incoming_profile
#print axioms caps_original_seven_incoming_ports
end W20ScalarT240.Terminal17ReturnSevenIncoming
