import P196.W20ScalarT240.Terminal57SevenFourteenHighCutsAlgebra
import P196.W20ScalarT240.Terminal57SevenFourthRefined
import P196.W20ScalarT240.Terminal61SixFourEightFifthActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal57SevenFourteenHighCuts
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

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]


private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have ha := a.isLt
  omega

private theorem moving60_facts (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+60-1=base+59 ∧ (base+60+1)%240=base+61 ∧
    clock (base+60-1)=0 ∧ advance (base+60-1)≠1 ∧
    clock (base+60)=1 ∧ advance (base+60)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem width_six_of_prefix (q : List Nat) (width : Nat)
    (hlen : q.length=width) (hp : q.take 6=[15,16,14,11,6,9]) : 6≤width := by
  have lengths := congrArg List.length hp
  simp only [List.length_take,List.length_cons,List.length_nil] at lengths
  rw [hlen] at lengths
  omega

/-- A generic same-row obstruction at moving60. Both source59 and
source60 scalar exits remain those of the original caps witness. -/
theorem caps_phase59_six_nine_high_cut_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+59) []).take 6=[15,16,14,11,6,9])
    (hcut : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1) :
    False := by
  have length59 := (edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))).1
  have hw6 : 6≤width := width_six_of_prefix _ width length59 hentry
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have c1 : c.val=1 := ccut.trans hcut
  have ceq : c=(1 : Fin 2) := Fin.ext c1
  have q59 := hentry
  have q60 : (rows.getD (base+60) []).take 6=[11,14,10,3,14,9] := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
    rw [q59,ceq] at out59
    exact out59.trans row60_fixed
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=[7,6,4,8,4+d.val] := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    rw [q60] at out60
    exact out60.trans (row61_fixed d)
  obtain ⟨e,ecut,_out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have left59 : leftLow (base+59) (cut (base+59))≤1 := by
    simpa only [lowCarryAt_zero] using ports59.2.2.2.1 0
  have left60 : leftLow (base+60) (cut (base+60))≤1 := by
    simpa only [lowCarryAt_zero] using ports60.2.2.2.1 0
  let l59 : Fin 2 := ⟨leftLow (base+59) (cut (base+59)),Nat.lt_succ_of_le left59⟩
  let l60 : Fin 2 := ⟨leftLow (base+60) (cut (base+60)),Nat.lt_succ_of_le left60⟩
  have lowA : lowCarryAt (rows.getD (base+59) []) (leftLow (base+59) (cut (base+59))) 6=0 := by
    change (norm ((rows.getD (base+59) []).take 6) l59.val).2=0
    rw [q59]
    exact low59_zero l59
  have lowB : lowCarryAt (rows.getD (base+60) []) (leftLow (base+60) (cut (base+60))) 6=1 := by
    change (norm ((rows.getD (base+60) []).take 6) l60.val).2=1
    rw [q60]
    exact low60_one l60
  have highA : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1 :=
    ccut.symm.trans c1
  have value60 : (rows.getD (base+60) []).getD 5 0=9 :=
    take_value _ [11,14,10,3,14,9] 6 5 (by decide) q60
  have previousDigit :
      highDigitAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=(9+d.val)%10 := by
    calc
      _ = ((rows.getD (base+60) []).getD 5 0+
          highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6)%10 :=
        highDigitAt_eq _ _ 5 (by
          rw [ports60.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = (9+d.val)%10 := by rw [value60,←dcut]
  obtain ⟨previous,next,clockA,advanceA,clockB,advanceB⟩ := moving60_facts base hb
  have edgeA0 := actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide))
  rw [(phase_facts base 59 hb (by decide)).2.1] at edgeA0
  have edgeA : edgeB width (base+60-1) (rows.getD (base+59) []) (rows.getD (base+60) [])=true := by
    simpa only [previous] using edgeA0
  have edgeB' := actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide))
  rw [next] at edgeB'
  have relation : e.val=1-d.val := by
    rcases bit_cases d with d0 | d1
    · rcases bit_cases e with e0 | e1
      · exact False.elim (MovingColumnDualTrap.moving_no_dual_trap width (base+60)
          (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
          edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw6
          lowB (dcut.symm.trans d0)
          (by simpa only [next] using ecut.symm.trans e0)
          (by simpa only [d0] using previousDigit))
      · simpa only [d0] using e1
    · rcases bit_cases e with e0 | e1
      · simpa only [d1] using e0
      · exact False.elim (MovingColumnDeadEnds.moving_no_high_dead_end width (base+60)
          (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
          edgeA edgeB' clockA advanceA clockB advanceB 6 (by decide) hw6
          (by simpa only [previous] using lowA)
          (by simpa only [previous] using highA)
          lowB (dcut.symm.trans d1)
          (by simpa only [next] using ecut.symm.trans e1)
          (by simpa only [d1] using previousDigit))
  exact Terminal61SixFourEightFifth.caps_phase61_six_four_eight_fifth_excluded
    width rows hc base hb d q61 (ecut.symm.trans relation)


/-- Both high cut5 inputs are actual suffixes. The moving60 destination
uses cut5, with source cut6; the source59 and source60 exits stay separate. -/
theorem caps_phase57_seven_fourteen_high_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 5=[8,9,7,7,14])
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1) :
    False := by
  have entry4 : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    have cropped := congrArg (List.take 4) hentry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5),List.take] using cropped
  have hw6 := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_width_six
    width rows hc base hb entry4
  obtain ⟨Z,A,B,C,D,prior⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb entry4
  have value14 : (rows.getD (base+57) []).getD 4 0=14 :=
    take_value _ [8,9,7,7,14] 5 4 (by decide) hentry
  have Z14 : Z.val=14 := prior.zval.trans value14
  have A1 : A.val=1 := fourteen_cut57 _ _ _ _ _ _ _ _ prior.scalar Z14
  have h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    prior.acut.symm.trans A1
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let value := (rows.getD (base+57) []).getD 5 0
  have sixRaw : (rows.getD (base+57) []).take 6=[8,9,7,7,14,value] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [value] :=
        take_succ_getD _ 5 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [8,9,7,7,14,value] :=
        congrArg (fun q : List Nat => q ++ [value]) hentry
  have valueBound : value≤18 := ports57.2.2.1 value
    (List.mem_of_mem_take (by rw [sixRaw]; simp))
  let z : Fin 19 := ⟨value,Nat.lt_succ_of_le valueBound⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,14,z.val] := sixRaw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58raw : (rows.getD (base+58) []).take 6=row58 z a := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59raw : (rows.getD (base+59) []).take 6=row59 z a b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58raw,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have gate57 : (z.val+a.val)/10=1 := by
    have rec := actual_cut width rows hc (base+57)
      (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 a acut
    change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
      (z.val+a.val)/10 at rec
    exact rec.symm.trans h57
  have gate58 : ((row58 z a).getD 5 0+b.val)/10=1 :=
    (actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
      5 hw6 _ q58raw b bcut).symm.trans h58
  have gate59 : ((row59 z a b).getD 5 0+c.val)/10=1 :=
    (actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      5 hw6 _ q59raw c ccut).symm.trans h59
  obtain ⟨z18,a1,c1⟩ := certificate z a b c gate57 gate58 gate59
  have zeq : z=(18 : Fin 19) := Fin.ext z18
  have aeq : a=(1 : Fin 2) := Fin.ext a1
  rw [zeq,aeq] at q58raw q59raw
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,18] :=
    q58raw.trans row58_fixed
  have q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,6,9] :=
    q59raw.trans (row59_fixed b)
  exact caps_phase59_six_nine_high_cut_excluded
    width rows hc base hb q59 (ccut.symm.trans c1)

#print axioms caps_phase59_six_nine_high_cut_excluded
#print axioms caps_phase57_seven_fourteen_high_cuts_excluded
end W20ScalarT240.Terminal57SevenFourteenHighCuts
