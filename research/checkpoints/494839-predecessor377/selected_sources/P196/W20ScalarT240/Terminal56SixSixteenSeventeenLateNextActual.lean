import P196.W20ScalarT240.Terminal56SixSixteenSeventeenLateNextAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenLater
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal56SixSixteenSeventeenLateNext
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

structure SixthTrace (rows : List (List Nat)) (base : Nat)
    (s : Fin 19) (a b c d : Fin 2) : Prop where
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

structure FifthTrace (rows : List (List Nat)) (base x : Nat)
    (e f g h : Fin 2) : Prop where
  ecut : e.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 5
  fcut : f.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 5
  gcut : g.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 5
  hcut : h.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 5
  q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,x]
  q70 : (rows.getD (base+70) []).take 5=row70 x e
  q71 : (rows.getD (base+71) []).take 5=row71 x e f
  q72 : (rows.getD (base+72) []).take 5=row72 x e f g
  q73 : (rows.getD (base+73) []).take 4=row73 x e f g h
  selected : (row73 x e f g h).getD 2 0∈[14,15,17]

private theorem attach_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (old : Terminal56SixSixteenSeventeenLater.ActualProfile width rows base) :
    ∃ s : Fin 19, ∃ a b c d : Fin 2, SixthTrace rows base s a b c d := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) old.prior.width_eight
  obtain ⟨s,sval,q65⟩ := actual_extend width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ old.prior.q65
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
      5 hw6 _ old.future.q66 _ value66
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
      5 hw6 _ old.future.q67 _ value67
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
      5 hw6 _ old.future.q68 _ value68
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 6 (by decide) hw6 5 (by decide)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ q65 a acut
  change highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=
    (s.val+a.val)/10 at rec65
  have first : (s.val+a.val)/10=1 := rec65.symm.trans old.prior.cut65five
  have rec66 := actual_cut width rows hc (base+66)
    (phase_lt base 66 hb (by decide)) 5 hw6 _ q66 b bcut
  change highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 5=
    (u66 s a+b.val)/10 at rec66
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 5 hw6 _ q67 c ccut
  change highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=
    (v67 s a b+c.val)/10 at rec67
  have third : (v67 s a b+c.val)/10=0 := rec67.symm.trans old.future.cut67five
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 5 hw6 _ q68 d dcut
  change highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=
    (w68 s a b c+d.val)/10 at rec68
  have fourth : (w68 s a b c+d.val)/10=1 := rec68.symm.trans old.future.cut68five
  have value69 : (rows.getD (base+69) []).getD 4 0=x69 s a b c := by
    have observed := take_value _ _ 5 4 (by decide) out68
    rw [q68] at observed
    change (rows.getD (base+69) []).getD 4 0=
      ((step 68 [3,18,10,9,9,w68 s a b c] d.val).take 5).getD 4 0 at observed
    exact observed.trans (coordinate68 (w68 s a b c) d fourth)
  have q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,x69 s a b c] := by
    exact append_value width rows hc (base+69) (phase_lt base 69 hb (by decide))
      4 (by omega) _ old.future.q69 _ value69
  have noDual : u66 s a=9 → b.val=0 → c.val≠0 := by
    intro hu hb0 hc0
    have literal66 : (rows.getD (base+66) []).take 6=[11,6,18,9,18,9] := by
      simpa only [hu] using q66
    exact no_zero_zero width rows hc base hb hw6 literal66
      (bcut.symm.trans hb0) (ccut.symm.trans hc0)
  exact ⟨s,a,b,c,d,{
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

private theorem attach_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (x : Nat) (hx : x=0 ∨ x=9)
    (q69 : (rows.getD (base+69) []).take 5=[12,10,1,0,x]) :
    ∃ e f g h : Fin 2, FifthTrace rows base x e f g h := by
  obtain ⟨e,ecut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 5 (by decide) hw5 5 (by decide)
  have q70 : (rows.getD (base+70) []).take 5=row70 x e := by
    change (rows.getD (base+70) []).take 5=
      (step 69 ((rows.getD (base+69) []).take 5) e.val).take 5 at out69
    simpa only [q69,row70] using out69
  obtain ⟨f,fcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 5 (by decide) hw5 5 (by decide)
  have q71 : (rows.getD (base+71) []).take 5=row71 x e f := by
    change (rows.getD (base+71) []).take 5=
      (step 70 ((rows.getD (base+70) []).take 5) f.val).take 5 at out70
    simpa only [q70,row71] using out70
  obtain ⟨g,gcut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 5 (by decide) hw5 5 (by decide)
  have q72 : (rows.getD (base+72) []).take 5=row72 x e f g := by
    change (rows.getD (base+72) []).take 5=
      (step 71 ((rows.getD (base+71) []).take 5) g.val).take 5 at out71
    simpa only [q71,row72] using out71
  obtain ⟨h,hcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 5 (by decide) hw5 4 (by decide)
  have q73 : (rows.getD (base+73) []).take 4=row73 x e f g h := by
    change (rows.getD (base+73) []).take 4=
      (step 72 ((rows.getD (base+72) []).take 5) h.val).take 4 at out72
    simpa only [q72,row73] using out72
  exact ⟨e,f,g,h,{
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    selected := fifth_certificate x e f g h hx }⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSeventeenLater.ActualProfile width rows base
  trace : ∃ s : Fin 19, ∃ a b c d e f g h : Fin 2,
    SixthTrace rows base s a b c d ∧ FifthTrace rows base (x69 s a b c) e f g h
  values65 : (rows.getD (base+65) []).getD 5 0∈[9,14]
  values69 : (rows.getD (base+69) []).getD 4 0=0 ∨
    (rows.getD (base+69) []).getD 4 0=9
  values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,17]

/-- The original17 caller retains every previous actual65/69 witness.
Four fresh cut6s and four fresh cut5s are attached to their own actual rows. -/
theorem caps_phase56_six_sixteen_seventeen_late_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ActualProfile width rows base := by
  have old := Terminal56SixSixteenSeventeenLater.caps_phase56_six_sixteen_seventeen_later_profile
    width rows hc base hb h56 h16 h17
  obtain ⟨s,a,b,c,d,t⟩ := attach_sixth width rows hc base hb old
  have values := sixth_values s a b c d (x69 s a b c) t.selected
  obtain ⟨e,f,g,h,future⟩ := attach_fifth width rows hc base hb
    (Nat.le_trans (by decide : 5≤8) old.prior.width_eight)
    (x69 s a b c) values.2 t.q69
  have values65 : (rows.getD (base+65) []).getD 5 0∈[9,14] := by
    rw [←t.sval]
    exact values.1
  have actual69 := take_value _ _ 5 4 (by decide) t.q69
  change (rows.getD (base+69) []).getD 4 0=x69 s a b c at actual69
  have values69 : (rows.getD (base+69) []).getD 4 0=0 ∨
      (rows.getD (base+69) []).getD 4 0=9 := by
    rw [actual69]
    exact values.2
  have actual73 := take_value _ _ 4 2 (by decide) future.q73
  have values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,17] := by
    rw [actual73]
    exact future.selected
  exact {
    prior := old
    trace := ⟨s,a,b,c,d,e,f,g,h,t,future⟩
    values65 := values65
    values69 := values69
    values73 := values73 }

theorem caps_phase56_six_sixteen_seventeen_late_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    (rows.getD (base+65) []).getD 5 0∈[9,14] ∧
    ((rows.getD (base+69) []).getD 4 0=0 ∨ (rows.getD (base+69) []).getD 4 0=9) ∧
    (rows.getD (base+73) []).getD 2 0∈[14,15,17] := by
  have p := caps_phase56_six_sixteen_seventeen_late_next_profile width rows hc base hb h56 h16 h17
  exact ⟨p.values65,p.values69,p.values73⟩

theorem caps_phase56_six_sixteen_seventeen_late_next_correlated
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ∃ s : Fin 19, ∃ a b c d e f g h : Fin 2,
      SixthTrace rows base s a b c d ∧ FifthTrace rows base (x69 s a b c) e f g h :=
  (caps_phase56_six_sixteen_seventeen_late_next_profile width rows hc base hb h56 h16 h17).trace

#print axioms caps_phase56_six_sixteen_seventeen_late_next_profile
#print axioms caps_phase56_six_sixteen_seventeen_late_next_values
#print axioms caps_phase56_six_sixteen_seventeen_late_next_correlated
end W20ScalarT240.Terminal56SixSixteenSeventeenLateNext
