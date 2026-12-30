import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosedAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightOneSeventhActual
import P196.W20ScalarT240.Terminal13LowSevenNine
import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196SixFourTenEdge
private abbrev getD_bound := p196SixFourTenBound
private abbrev take_value := p196SixFourTenTakeValue
private abbrev moving_cell := p196SixFourTenMoving
private abbrev actual_forward := p196TwoOneNinthForward
private abbrev actual_cut := p196TwoOneNinthCut
private abbrev actual_extend := p196TwoOneNinthExtend

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤68) :
    edgeB width (base+s) (rows.getD (base+s) []) (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem width_eleven (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw10 : 10≤width)
    (entry : (rows.getD (base+53) []).take 9=[12,10,5,6,7,6,4,10,8])
    (cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=1) :
    11≤width := by
  by_cases hw11 : 11≤width
  · exact hw11
  · have hwEq : width=10 := by omega
    have ports := edge_ports width (base+53) _ _ (phase_edge width rows hc base hb 53 (by decide))
    let L : Fin 2 := ⟨leftLow (base+53) (cut (base+53)),
      Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    have low9 : lowCarryAt (rows.getD (base+53) [])
        (leftLow (base+53) (cut (base+53))) 9=0 := by
      change (norm ((rows.getD (base+53) []).take 9)
        (leftLow (base+53) (cut (base+53)))).2=0
      rw [entry]
      exact (source_low L).1
    have odd : (base+53)%2=1 := by rcases hb with rfl | rfl | rfl <;> decide
    have tailCarry := caps_odd_tail_carry width rows hc (base+53) (by omega) odd
    have lowExit : lowCarryAt (rows.getD (base+53) [])
        (leftLow (base+53) (cut (base+53))) 9=scalarCarry (base+53) := by
      simpa only [hwEq,tailLow,lowCarryAt] using tailCarry
    have carryZero : scalarCarry (base+53)=0 := lowExit.symm.trans low9
    have digit : (rows.getD (base+53) []).getD 9 0=scalar (base+53) := by
      simpa only [hwEq,tailDigit] using caps_scalar_tail width rows hc (base+53) (by omega)
    have highExit : highCarryAt (rows.getD (base+53) [])
        (scalarCarry (base+53)) 10=scalarCarry (base+53) := by
      simpa only [ports.1,hwEq] using
        highCarryAt_length (rows.getD (base+53) []) (scalarCarry (base+53))
    have index9 : 9<(rows.getD (base+53) []).length := by rw [ports.1]; omega
    have recurrence := highCarryAt_eq (rows.getD (base+53) [])
      (scalarCarry (base+53)) 9 index9
    rw [cut53,digit,highExit] at recurrence
    have physical := (scalar_facts_all (base+53)).2.2.1
    omega

private theorem incoming_tenth (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hw11 : 11≤width)
    (prior : Terminal53SixFourTenNinthSource.ActualProfile width rows base)
    (eight : (rows.getD (base+53) []).getD 8 0=8) :
    (rows.getD (base+53) []).getD 9 0≤10 ∧
    ((rows.getD (base+53) []).getD 9 0=10 →
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 10=0) := by
  have edge52 := phase_edge width rows hc base hb 52 (by decide)
  have ports52 := edge_ports width (base+52) _ _ edge52
  have ports53 := edge_ports width (base+53) _ _ (phase_edge width rows hc base hb 53 (by decide))
  have i10 : 10<(rows.getD (base+52) []).length := by rw [ports52.1]; omega
  have i9 : 9<(rows.getD (base+52) []).length := by omega
  have i8 : 8<(rows.getD (base+52) []).length := by omega
  have clock52 : clock (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  let n := (rows.getD (base+52) []).getD 8 0
  let p := (rows.getD (base+52) []).getD 9 0
  let k := highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 10
  let L := lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 8
  have pBound : p≤18 := getD_bound _ 9 ports52.2.2.1
  have kBound : k≤1 := ports52.2.2.2.2.1 10
  have lBound : L≤1 := ports52.2.2.2.1 8
  have image8 := moving_cell width (base+52) _ _ edge52 clock52 advance52 8 (by omega)
  rw [lowDigitAt_eq _ _ 9 i9,highDigitAt_eq _ _ 8 i8,
    lowCarryAt_succ _ _ 8 i8,highCarryAt_eq _ _ 9 i9] at image8
  change (rows.getD (base+53) []).getD 8 0=
    (p+(n+L)/10)%10+(n+(p+k)/10)%10 at image8
  have picked := incoming_inverse n p k L prior.ninth52 pBound kBound lBound
    (image8.symm.trans eight)
  have highBound : (p+k)%10≤1 := by
    rcases picked with pzero | ⟨pnine,kone⟩ <;> omega
  have image9 := moving_cell width (base+52) _ _ edge52 clock52 advance52 9 (by omega)
  rw [highDigitAt_eq _ _ 9 i9] at image9
  change (rows.getD (base+53) []).getD 9 0=
    lowDigitAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 10+
      (p+k)%10 at image9
  have lowBound : lowDigitAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 10≤9 := by
    rw [lowDigitAt_eq _ _ 10 i10]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have upper : (rows.getD (base+53) []).getD 9 0≤10 := by omega
  refine ⟨upper,?_⟩
  intro ten
  have highOne : (p+k)%10=1 := by omega
  have pZero : p=0 := by
    rcases picked with pzero | ⟨pnine,kone⟩
    · exact pzero
    · omega
  have kOne : k=1 := by omega
  have low10 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 10=0 := by
    have h := lowCarryAt_succ (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 9 i9
    have bound := ports52.2.2.2.1 9
    change lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 10=
        (p+lowCarryAt (rows.getD (base+52) [])
          (leftLow (base+52) (cut (base+52))) 9)/10 at h
    rw [pZero,Nat.zero_add] at h
    omega
  have nextBound := getD_bound (rows.getD (base+52) []) 10 ports52.2.2.1
  have nextNine : (rows.getD (base+52) []).getD 10 0=9 := by
    rw [lowDigitAt_eq _ _ 10 i10,low10,Nat.add_zero,highOne] at image9
    omega
  have rec10 := highCarryAt_eq (rows.getD (base+52) [])
    (scalarCarry (base+52)) 10 i10
  have high11Bound := ports52.2.2.2.2.1 11
  have high11 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 11=1 := by
    change k=((rows.getD (base+52) []).getD 10 0+
      highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 11)/10 at rec10
    rw [kOne,nextNine] at rec10
    omega
  have low11 : lowCarryAt (rows.getD (base+52) [])
      (leftLow (base+52) (cut (base+52))) 11=0 := by
    rw [lowCarryAt_succ _ _ 10 i10,nextNine,low10]
    rfl
  have previous : highDigitAt (rows.getD (base+52) []) (scalarCarry (base+52)) 10=0 := by
    rw [highDigitAt_eq _ _ 10 i10,nextNine,high11]
    rfl
  have targetBound := ports53.2.2.2.2.1 10
  by_cases zero : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 10=0
  · exact zero
  · have one : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 10=1 := by omega
    have edge51 : edgeB width (base+52-1) (rows.getD (base+51) [])
        (rows.getD (base+52) [])=true := by
      simpa only [show base+52-1=base+51 by omega]
        using phase_edge width rows hc base hb 51 (by decide)
    have clock51 : clock (base+52-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
    have advance51 : advance (base+52-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
    have next52 : (base+52+1)%240=base+53 := by omega
    exact False.elim (MovingColumnTrap.moving_no_trap width (base+52)
      (rows.getD (base+51) []) (rows.getD (base+52) []) (rows.getD (base+53) [])
      edge51 edge52 clock51 advance51 clock52 advance52
      11 (by decide) hw11 low11 high11
      (by simpa only [next52] using one) previous)

private theorem profile_eight_excluded (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61FourteenEightOneSeventh.OriginalProfile width rows base)
    (eight : (rows.getD (base+53) []).getD 8 0=8) : False := by
  obtain ⟨z,v,a0,b0,c0,d0,e0,f0,g0,h0,old⟩ := prior.prior
  have zEight : z.val=8 := old.zval.trans eight
  have zEq : z=(8 : Fin 19) := Fin.ext zEight
  subst z
  have aOne : a0.val=1 := by
    have abit := a0.isLt
    by_cases azero : a0.val=0
    · have aEq : a0=(0 : Fin 2) := Fin.ext azero
      subst a0
      have vEight : v.val=8 :=
        (old.vval.trans (take_value _ _ 9 8 (by decide) old.q55)).trans (eight_low55 b0)
      have picked := old.selected55
      rcases picked with picked | picked <;> omega
    · omega
  have aEq : a0=(1 : Fin 2) := Fin.ext aOne
  subst a0
  have literal55 : (rows.getD (base+55) []).take 9=[7,6,3,5,8,8,2,10,9] :=
    old.q55.trans (eight_rows.2 b0)
  have vNine : v.val=9 := old.vval.trans (take_value _ _ 9 8 (by decide) literal55)
  have vEq : v=(9 : Fin 19) := Fin.ext vNine
  subst v
  have cOne : c0.val=1 := by
    have picked := old.selected55
    rcases picked with picked | picked
    · exact picked.2
    · omega
  have cEq : c0=(1 : Fin 2) := Fin.ext cOne
  subst c0
  have cut53nine : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=1 :=
    old.acut.symm
  have cut55nine : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9=1 :=
    old.ccut.symm
  have hw11 := width_eleven width rows hc base hb old.width_ten old.q53 cut53nine
  have incoming := incoming_tenth width rows hc base hb hw11 old.incoming eight
  have hw10 : 10≤width := by omega
  obtain ⟨x,xval,q53⟩ := actual_extend width rows hc (base+53) (by omega)
    9 hw10 [12,10,5,6,7,6,4,10,8] old.q53
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 10 (by decide) hw10 10 (by decide)
  have q54 : (rows.getD (base+54) []).take 10=row54 x a := by
    change (rows.getD (base+54) []).take 10=
      (step 53 ((rows.getD (base+53) []).take 10) a.val).take 10 at out53
    rw [q53] at out53
    exact out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 10 (by decide) hw10 10 (by decide)
  have q55 : (rows.getD (base+55) []).take 10=row55 x a b := by
    change (rows.getD (base+55) []).take 10=
      (step 54 ((rows.getD (base+54) []).take 10) b.val).take 10 at out54
    rw [q54] at out54
    exact out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 10 (by decide) hw10 10 (by decide)
  have q56 : (rows.getD (base+56) []).take 10=row56 x a b c := by
    change (rows.getD (base+56) []).take 10=
      (step 55 ((rows.getD (base+55) []).take 10) c.val).take 10 at out55
    rw [q55] at out55
    exact out55
  have gate53 : (x.val+a.val)/10=1 :=
    (actual_cut width rows hc (base+53) (by omega) 9 hw10 _ q53 a acut).symm.trans cut53nine
  have gate55 : ((row55 x a b).getD 9 0+c.val)/10=1 :=
    (actual_cut width rows hc (base+55) (by omega) 9 hw10 _ q55 c ccut).symm.trans cut55nine
  have xBound : x.val≤10 := by simpa only [xval] using incoming.1
  have aBound := a.isLt
  have xChoices : x.val=9 ∨ x.val=10 := by omega
  rcases xChoices with xNine | xTen
  · have xEq : x=(9 : Fin 19) := Fin.ext xNine
    subst x
    have aOne : a.val=1 := by omega
    have aEq : a=(1 : Fin 2) := Fin.ext aOne
    subst a
    have highCuts := high_gates b c gate55
    have literal54 : (rows.getD (base+54) []).take 10=[5,1,11,12,14,12,9,0,18,9] :=
      q54.trans high_row
    let L53 : Fin 2 := ⟨leftLow (base+53) (cut (base+53)),
      Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    let L54 : Fin 2 := ⟨leftLow (base+54) (cut (base+54)),
      Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
    have low53 : lowCarryAt (rows.getD (base+53) [])
        (leftLow (base+53) (cut (base+53))) 10=0 := by
      change (norm ((rows.getD (base+53) []).take 10)
        (leftLow (base+53) (cut (base+53)))).2=0
      rw [q53]
      exact (source_low L53).2
    have low54 : lowCarryAt (rows.getD (base+54) [])
        (leftLow (base+54) (cut (base+54))) 10=1 := by
      change (norm ((rows.getD (base+54) []).take 10)
        (leftLow (base+54) (cut (base+54)))).2=1
      rw [literal54]
      exact middle_high L54
    have cut53ten : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 10=1 :=
      acut.symm
    have cut54ten : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 10=1 :=
      bcut.symm.trans highCuts.1
    have cut55ten : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 10=1 :=
      ccut.symm.trans highCuts.2
    have ports54 := edge_ports width (base+54) _ _ (phase_edge width rows hc base hb 54 (by decide))
    have i9 : 9<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
    have previous : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 9=0 := by
      rw [highDigitAt_eq _ _ 9 i9,take_value _ _ 10 9 (by decide) literal54,cut54ten]
      rfl
    have edge53 : edgeB width (base+54-1) (rows.getD (base+53) [])
        (rows.getD (base+54) [])=true := by
      simpa only [show base+54-1=base+53 by omega]
        using phase_edge width rows hc base hb 53 (by decide)
    have edge54 := phase_edge width rows hc base hb 54 (by decide)
    have clock53 : clock (base+54-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
    have advance53 : advance (base+54-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
    have clock54 : clock (base+54)=1 := by rcases hb with rfl | rfl | rfl <;> decide
    have advance54 : advance (base+54)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
    have next54 : (base+54+1)%240=base+55 := by omega
    exact Terminal13LowSevenNine.shifted_no_high_dead_end width (base+54)
      (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
      edge53 edge54 clock53 advance53 clock54 advance54 10 (by decide) hw10
      (by simpa only [show base+54-1=base+53 by omega] using low53)
      (by simpa only [show base+54-1=base+53 by omega] using cut53ten)
      low54 cut54ten (by simpa only [next54] using cut55ten) previous
  · have xEq : x=(10 : Fin 19) := Fin.ext xTen
    subst x
    have cut53ten : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 10=0 :=
      incoming.2 xval.symm
    have aZero : a.val=0 := acut.trans cut53ten
    have aEq : a=(0 : Fin 2) := Fin.ext aZero
    subst a
    have cOne : c.val=1 := by
      have digit : (row55 10 0 b).getD 9 0=9 := (low_future b 0 0 0).1
      rw [digit] at gate55
      have cb := c.isLt
      omega
    have cEq : c=(1 : Fin 2) := Fin.ext cOne
    subst c
    obtain ⟨d,dcut,out56⟩ := actual_forward width rows hc base hb
      56 (by decide) 10 (by decide) hw10 9 (by decide)
    have q57 : (rows.getD (base+57) []).take 9=row57 10 0 b 1 d := by
      change (rows.getD (base+57) []).take 9=
        (step 56 ((rows.getD (base+56) []).take 10) d.val).take 9 at out56
      rw [q56] at out56
      exact out56
    obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
      57 (by decide) 9 (by decide) (by omega) 9 (by decide)
    have q58 : (rows.getD (base+58) []).take 9=row58 10 0 b 1 d e := by
      change (rows.getD (base+58) []).take 9=
        (step 57 ((rows.getD (base+57) []).take 9) e.val).take 9 at out57
      rw [q57] at out57
      exact out57
    obtain ⟨f,fcut,out58⟩ := actual_forward width rows hc base hb
      58 (by decide) 9 (by decide) (by omega) 9 (by decide)
    have q59 : (rows.getD (base+59) []).take 9=row59 10 0 b 1 d e f := by
      change (rows.getD (base+59) []).take 9=
        (step 58 ((rows.getD (base+58) []).take 9) f.val).take 9 at out58
      rw [q58] at out58
      exact out58
    have lowRows := low_future b d e f
    have rec56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9=
        ((row56 10 0 b 1).getD 9 0+d.val)/10 :=
      actual_cut width rows hc (base+56) (by omega) 9 hw10 _ q56 d dcut
    have dZero : d0.val=0 := by
      rw [←old.dcut,lowRows.2.1] at rec56
      have bit := d.isLt
      omega
    have rec57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8=
        ((row57 10 0 b 1 d).getD 8 0+e.val)/10 :=
      actual_cut width rows hc (base+57) (by omega) 8 (by omega) _ q57 e ecut
    have eZero : e0.val=0 := by
      rw [←old.ecut,lowRows.2.2.1] at rec57
      have bit := e.isLt
      omega
    have ports59 := edge_ports width (base+59) _ _ (phase_edge width rows hc base hb 59 (by decide))
    have i8 : 8<(rows.getD (base+59) []).length := by rw [ports59.1]; omega
    have rec59 := highCarryAt_eq (rows.getD (base+59) []) (scalarCarry (base+59)) 8 i8
    have value59 : (rows.getD (base+59) []).getD 8 0=2+e.val :=
      (take_value _ _ 9 8 (by decide) q59).trans lowRows.2.2.2
    have gZero : g0.val=0 := by
      rw [←old.gcut,value59] at rec59
      have bit := e.isLt
      have high := ports59.2.2.2.2.1 9
      omega
    have dEq : d0=(0 : Fin 2) := Fin.ext dZero
    have eEq : e0=(0 : Fin 2) := Fin.ext eZero
    have gEq : g0=(0 : Fin 2) := Fin.ext gZero
    subst d0
    subst e0
    subst g0
    have fourth : (rows.getD (base+61) []).getD 6 0=4 :=
      (take_value _ _ 7 6 (by decide) old.q61).trans (late_four f0 h0)
    have values := prior.seventh61
    rw [fourth] at values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    omega

theorem caps_phase56_six_sixteen_sixteen_two_one_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1)
    (eight : (rows.getD (base+53) []).getD 8 0=8) : False := by
  have prior := Terminal61FourteenEightOneSeventh.caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact profile_eight_excluded width rows hc base hb prior eight

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61FourteenEightOneSeventh.OriginalProfile width rows base
  ninth53 : (rows.getD (base+53) []).getD 8 0=9
  cut53_nine : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=0
  q53 : (rows.getD (base+53) []).take 9=[12,10,5,6,7,6,4,10,9]

theorem caps_phase56_six_sixteen_sixteen_two_one_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    OriginalProfile width rows base := by
  have prior := Terminal61FourteenEightOneSeventh.caps_phase56_six_sixteen_sixteen_two_one_seventh_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  obtain ⟨z,v,a,b,c,d,e,f,g,h,old⟩ := prior.prior
  have choices : (rows.getD (base+53) []).getD 8 0=8 ∨
      (rows.getD (base+53) []).getD 8 0=9 := by
    simpa only [old.zval] using old.selected53
  have ninth53 : (rows.getD (base+53) []).getD 8 0=9 := by
    rcases choices with eight | nine
    · exact False.elim (profile_eight_excluded width rows hc base hb prior eight)
    · exact nine
  have zNine : z.val=9 := old.zval.trans ninth53
  have rec53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=
      (z.val+a.val)/10 :=
    actual_cut width rows hc (base+53) (by omega) 8
      (Nat.le_trans (by decide : 9≤10) old.width_ten) _ old.q53 a old.acut
  have cut53eight : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8=0 :=
    old.prior.prior.prior.incoming.cut53_eight
  have aZero : a.val=0 := by
    rw [cut53eight,zNine] at rec53
    have bound := a.isLt
    omega
  have cut53nine : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=0 :=
    old.acut.symm.trans aZero
  have q53 : (rows.getD (base+53) []).take 9=[12,10,5,6,7,6,4,10,9] := by
    simpa only [zNine] using old.q53
  exact ⟨prior,ninth53,cut53nine,q53⟩

theorem caps_phase56_six_sixteen_sixteen_two_one_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hOne : (rows.getD (base+61) []).getD 5 0=1) :
    (rows.getD (base+53) []).getD 8 0=9 ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 9=0 ∧
    (rows.getD (base+65) []).getD 4 0=6 := by
  have p := caps_phase56_six_sixteen_sixteen_two_one_nine_profile
    width rows hc base hb h56 h16 hSixteen hTwo hOne
  exact ⟨p.ninth53,p.cut53_nine,p.prior.fifth65⟩

#print axioms caps_phase56_six_sixteen_sixteen_two_one_eight_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_one_nine_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_one_nine_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoOneEightClosed
