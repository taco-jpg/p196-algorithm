import P196.W20ScalarT240.Terminal65ThirteenEightFourteenFifthActual
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenLateNextAlgebra
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal65ThirteenEightFourteenEighteen
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal65ThirteenEightFourteenFifth Terminal56SixSixteenSeventeenLateNext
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤73) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤72) :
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
    (s : Nat) (hs : s≤72) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ v : Fin 19, v.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [v.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let v0 := (rows.getD t []).getD n 0
  have raw : (rows.getD t []).take (n+1)=p ++ [v0] := by
    calc
      _ = (rows.getD t []).take n ++ [v0] := take_succ_getD _ n (by
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw)
      _ = p ++ [v0] := congrArg (fun q : List Nat => q ++ [v0]) hp
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨⟨v0,Nat.lt_succ_of_le vb⟩,rfl,raw⟩

private theorem append_value
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p)
    (v : Nat) (hv : (rows.getD t []).getD n 0=v) :
    (rows.getD t []).take (n+1)=p ++ [v] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  rw [take_succ_getD _ n (by rw [ports.1]; omega),hp,hv]

private theorem shifted66_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+66-1=base+65 ∧ (base+66+1)%240=base+67 ∧
    clock (base+66-1)=0 ∧ advance (base+66-1)≠1 ∧
    clock (base+66)=1 ∧ advance (base+66)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem no_zero_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (q66 : (rows.getD (base+66) []).take 6=[11,6,18,9,18,9])
    (h66 : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6=0)
    (h67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6=0) :
    False := by
  rcases shifted66_phases base hb with ⟨previous,next,clockA,advanceA,clockB,advanceB⟩
  have edgeA := actual_edge width rows hc (base+65) (phase_lt base 65 hb (by decide))
  have next65 : (base+65+1)%240=base+66 := (phase_facts base 65 hb (by decide)).2.1
  rw [next65] at edgeA
  have edgeB' := actual_edge width rows hc (base+66) (phase_lt base 66 hb (by decide))
  rw [next] at edgeB'
  let l : Fin 2 := ⟨leftLow (base+66) (cut (base+66)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low : lowCarryAt (rows.getD (base+66) [])
      (leftLow (base+66) (cut (base+66))) 6=1 := by
    change (norm ((rows.getD (base+66) []).take 6) l.val).2=1
    rw [q66]
    exact low66_one l
  have edgePorts := edge_ports width (base+66) _ _ edgeB'
  have index : 5<(rows.getD (base+66) []).length := by
    rw [edgePorts.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have value : (rows.getD (base+66) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q66
  have previousDigit : highDigitAt (rows.getD (base+66) [])
      (scalarCarry (base+66)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index,value,h66]
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+66)
    (rows.getD (base+65) []) (rows.getD (base+66) []) (rows.getD (base+67) [])
    (by simpa only [previous] using edgeA) edgeB'
    clockA advanceA clockB advanceB 6 (by decide) hw6 low h66
    (by simpa only [next] using h67) previousDigit

private theorem row66_eighteen : row66 18 1=[11,6,18,9,18] := by
  rfl

private theorem row67_eighteen : ∀ b : Fin 2,
    row67 18 1 b=[11,8,15,9,9] := by
  decide +kernel

private theorem row68_eighteen (b : Fin 2) :
    row68 18 1 b 0=[3,18,10,9,9] := by
  change (Terminal76Boundary.step 67 (row67 18 1 b) 0).take 5=_
  rw [row67_eighteen]
  rfl

private theorem row69_eighteen (b : Fin 2) :
    row69 18 1 b 0 1=[12,10,1,0] := by
  change (Terminal76Boundary.step 68 (row68 18 1 b 0) 1).take 4=_
  rw [row68_eighteen]
  rfl

private theorem zero_port (c : Fin 2) (h : (9+c.val)/10=0) : c.val=0 := by
  have hc := c.isLt
  omega

private theorem one_port (d : Fin 2) (h : (9+d.val)/10=1) : d.val=1 := by
  have hd := d.isLt
  omega



private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

/-- The zero65 inlet leaves the66 and68 inlets independent. -/
private theorem row69_eighteen_zero (b c d : Fin 2) :
    row69 18 0 b c d=[12,10,1,8+c.val] := by
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

structure FiveProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior65 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w a b c d ∧
    w.val=18 ∧ a.val=1 ∧ c.val=0 ∧ d.val=1
  later69 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w a b c d ∧ w.val=0
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]
  q66 : (rows.getD (base+66) []).take 5=[11,6,18,9,18]
  q67 : (rows.getD (base+67) []).take 5=[11,8,15,9,9]
  q68 : (rows.getD (base+68) []).take 5=[3,18,10,9,9]
  q69 : (rows.getD (base+69) []).take 4=[12,10,1,0]
  cut65five : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1
  cut67five : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0
  cut68five : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=1
  values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18]


/-- Generic65 entry only. The prior65 and future69 profiles remain complete. -/
theorem caps_phase65_thirteen_eight_fourteen_eighteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]) :
    FiveProfile rows base := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry4 : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    have observed := congrArg (List.take 4) entry65
    simpa only [List.take_take] using observed
  obtain ⟨w,A,B,C,D,p⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb entry4
  have w18 : w.val=18 := p.wval.trans
    (take_value _ [5,13,8,14,18] 5 4 (by decide) entry65)
  have ww : w=(18 : Fin 19) := Fin.ext w18
  obtain ⟨v,a4,b4,c4,d4,old65⟩ := p.prior
  have entry69 : (rows.getD (base+69) []).take 3=[12,10,1] :=
    old65.trace.q69.trans old65.selected.2.2.2.2.2
  obtain ⟨u,E,F,G,H,later⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb entry69
  have values69 : (rows.getD (base+69) []).getD 3 0∈[0,1,2,3,5,6,7] := by
    have selected := Terminal69OneFourth.source_values _ _ later.selected
    simpa only [later.wval] using selected
  have A1 : A.val=1 := by
    have boundA := A.isLt
    by_cases one : A.val=1
    · exact one
    · have notOne := one
      have AA0 : A=(0 : Fin 2) := Fin.ext (by omega)
      have badRow := p.q69
      rw [ww,AA0,row69_eighteen_zero] at badRow
      have observed : (rows.getD (base+69) []).getD 3 0=8+C.val :=
        take_value _ [12,10,1,8+C.val] 4 3 (by decide) badRow
      rw [observed] at values69
      simp only [List.mem_cons,List.not_mem_nil,or_false] at values69
      have boundC := C.isLt
      omega
  have AA : A=(1 : Fin 2) := Fin.ext A1
  have q66 : (rows.getD (base+66) []).take 5=[11,6,18,9,18] := by
    have observed := p.q66
    rw [ww,AA,row66_eighteen] at observed
    exact observed
  have q67 : (rows.getD (base+67) []).take 5=[11,8,15,9,9] := by
    have observed := p.q67
    rw [ww,AA,row67_eighteen] at observed
    exact observed
  have old67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=0 :=
    old65.trace.ccut.symm.trans old65.selected.2.1
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ q67 C p.ccut
  change highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=
    (9+C.val)/10 at rec67
  have C0 : C.val=0 := zero_port C (rec67.symm.trans old67)
  have CC : C=(0 : Fin 2) := Fin.ext C0
  have q68 : (rows.getD (base+68) []).take 5=[3,18,10,9,9] := by
    have observed := p.q68
    rw [ww,AA,CC,row68_eighteen] at observed
    exact observed
  have old68 : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=1 :=
    old65.trace.dcut.symm.trans old65.selected.2.2.1
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 4 hw5 _ q68 D p.dcut
  change highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=
    (9+D.val)/10 at rec68
  have D1 : D.val=1 := one_port D (rec68.symm.trans old68)
  have DD : D=(1 : Fin 2) := Fin.ext D1
  have q69 : (rows.getD (base+69) []).take 4=[12,10,1,0] := by
    have observed := p.q69
    rw [ww,AA,CC,DD,row69_eighteen] at observed
    exact observed
  have u0 : u.val=0 := later.wval.trans
    (take_value _ [12,10,1,0] 4 3 (by decide) q69)
  have selected73 : (Terminal69OneFourth.row73 u E F G H).getD 2 0∈[14,15,16,17,18] := by
    simpa [Terminal69OneFourth.Selected,u0] using later.selected
  have actual73 := take_value _ _ 3 2 (by decide) later.q73
  have values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18] := by
    rw [actual73]
    exact selected73
  exact {
    prior65 := ⟨w,A,B,C,D,p,w18,A1,C0,D1⟩
    later69 := ⟨u,E,F,G,H,later,u0⟩
    q65 := entry65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    cut65five := p.acut.symm.trans A1
    cut67five := p.ccut.symm.trans C0
    cut68five := p.dcut.symm.trans D1
    values73 := values73 }

theorem caps_phase65_thirteen_eight_fourteen_eighteen_cut5_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]) :
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1 :=
  (caps_phase65_thirteen_eight_fourteen_eighteen_profile width rows hc base hb entry65).cut65five


structure SixthProfile (rows : List (List Nat)) (base : Nat)
    (s : Fin 19) (a b c d : Fin 2) : Prop where
  prior : FiveProfile rows base
  sval : s.val=(rows.getD (base+65) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 6
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 6
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 6
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,18,s.val]
  q66 : (rows.getD (base+66) []).take 6=[11,6,18,9,18,u66 s a]
  q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,9,v67 s a b]
  q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,9,w68 s a b c]
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,x69 s a b c]
  old66cut : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 5=
    (u66 s a+b.val)/10
  selected : SixthPort s a b c d (x69 s a b c)

private theorem attach_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width) (old : FiveProfile rows base) :
    ∃ s : Fin 19, ∃ a b c d : Fin 2, SixthProfile rows base s a b c d := by
  obtain ⟨s,sval,q65⟩ := actual_extend width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ old.q65
  change (rows.getD (base+65) []).take 6=[5,13,8,14,18,s.val] at q65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 6 (by decide) hw6 6 (by decide)
  have value66 : (rows.getD (base+66) []).getD 5 0=u66 s a := by
    have observed := take_value _ _ 6 5 (by decide) out65
    rw [q65] at observed
    change (rows.getD (base+66) []).getD 5 0=
      ((step 65 [5,13,8,14,18,s.val] a.val).take 6).getD 5 0 at observed
    exact observed.trans (coordinate65 s a)
  have q66 : (rows.getD (base+66) []).take 6=[11,6,18,9,18,u66 s a] := by
    exact append_value width rows hc (base+66) (phase_lt base 66 hb (by decide))
      5 hw6 _ old.q66 _ value66
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 6 (by decide) hw6 6 (by decide)
  have value67 : (rows.getD (base+67) []).getD 5 0=v67 s a b := by
    have observed := take_value _ _ 6 5 (by decide) out66
    rw [q66] at observed
    change (rows.getD (base+67) []).getD 5 0=
      ((step 66 [11,6,18,9,18,u66 s a] b.val).take 6).getD 5 0 at observed
    exact observed.trans (coordinate66 (u66 s a) b (u66_bound s a) (Nat.le_of_lt_succ b.isLt))
  have q67 : (rows.getD (base+67) []).take 6=[11,8,15,9,9,v67 s a b] := by
    exact append_value width rows hc (base+67) (phase_lt base 67 hb (by decide))
      5 hw6 _ old.q67 _ value67
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 6 (by decide) hw6 6 (by decide)
  have value68 : (rows.getD (base+68) []).getD 5 0=w68 s a b c := by
    have observed := take_value _ _ 6 5 (by decide) out67
    rw [q67] at observed
    change (rows.getD (base+68) []).getD 5 0=
      ((step 67 [11,8,15,9,9,v67 s a b] c.val).take 6).getD 5 0 at observed
    exact observed.trans (coordinate67 (v67 s a b) c)
  have q68 : (rows.getD (base+68) []).take 6=[3,18,10,9,9,w68 s a b c] := by
    exact append_value width rows hc (base+68) (phase_lt base 68 hb (by decide))
      5 hw6 _ old.q68 _ value68
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ q65 a acut
  change highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=
    (s.val+a.val)/10 at rec65
  have first : (s.val+a.val)/10=1 := rec65.symm.trans old.cut65five
  have rec66 := actual_cut width rows hc (base+66)
    (phase_lt base 66 hb (by decide)) 5 hw6 _ q66 b bcut
  change highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 5=
    (u66 s a+b.val)/10 at rec66
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 5 hw6 _ q67 c ccut
  change highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=
    (v67 s a b+c.val)/10 at rec67
  have third : (v67 s a b+c.val)/10=0 := rec67.symm.trans old.cut67five
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 5 hw6 _ q68 d dcut
  change highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=
    (w68 s a b c+d.val)/10 at rec68
  have fourth : (w68 s a b c+d.val)/10=1 := rec68.symm.trans old.cut68five
  have value69 : (rows.getD (base+69) []).getD 4 0=x69 s a b c := by
    have observed := take_value _ _ 5 4 (by decide) out68
    rw [q68] at observed
    change (rows.getD (base+69) []).getD 4 0=
      ((step 68 [3,18,10,9,9,w68 s a b c] d.val).take 5).getD 4 0 at observed
    exact observed.trans (coordinate68 (w68 s a b c) d fourth)
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,x69 s a b c] := by
    exact append_value width rows hc (base+69) (phase_lt base 69 hb (by decide))
      4 (by omega) _ old.q69 _ value69
  have noDual : u66 s a=9 → b.val=0 → c.val≠0 := by
    intro hu hb0 hc0
    have literal66 : (rows.getD (base+66) []).take 6=[11,6,18,9,18,9] := by
      simpa only [hu] using q66
    exact no_zero_zero width rows hc base hb hw6 literal66
      (bcut.symm.trans hb0) (ccut.symm.trans hc0)
  exact ⟨s,a,b,c,d,{
    prior := old
    sval := sval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q65 := q65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    old66cut := rec66
    selected := sixth_certificate s a b c d first third fourth noDual }⟩

theorem caps_phase65_thirteen_eight_fourteen_eighteen_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]) :
    ∃ s : Fin 19, ∃ a b c d : Fin 2, SixthProfile rows base s a b c d := by
  have old := caps_phase65_thirteen_eight_fourteen_eighteen_profile width rows hc base hb entry65
  exact attach_sixth width rows hc base hb hw6 old

theorem caps_phase65_thirteen_eight_fourteen_eighteen_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18]) :
    (rows.getD (base+65) []).getD 5 0∈[9,14] := by
  obtain ⟨s,a,b,c,d,p⟩ :=
    caps_phase65_thirteen_eight_fourteen_eighteen_sixth_profile width rows hc base hb hw6 entry65
  have selected := sixth_values s a b c d (x69 s a b c) p.selected
  simpa only [p.sval] using selected.1

#print axioms caps_phase65_thirteen_eight_fourteen_eighteen_profile
#print axioms caps_phase65_thirteen_eight_fourteen_eighteen_cut5_one
#print axioms caps_phase65_thirteen_eight_fourteen_eighteen_sixth_profile
#print axioms caps_phase65_thirteen_eight_fourteen_eighteen_sixth_values
end W20ScalarT240.Terminal65ThirteenEightFourteenEighteen
