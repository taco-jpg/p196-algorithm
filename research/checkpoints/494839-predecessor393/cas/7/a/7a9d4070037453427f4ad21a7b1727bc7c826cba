import P196.W20ScalarT240.Terminal65FifteenFourthAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal65FifteenFourth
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

/-- The old third profile and all new fourth inlets are attached to the
same source65 and the same four actual edges. -/
structure ActualTrace (rows : List (List Nat)) (base : Nat)
    (z w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ y v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y v A B C D
  zval : z.val=(rows.getD (base+65) []).getD 2 0
  wval : w.val=(rows.getD (base+65) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4
  q65 : (rows.getD (base+65) []).take 4=[5,15,z.val,w.val]
  q66 : (rows.getD (base+66) []).take 4=row66 z.val w a
  q67 : (rows.getD (base+67) []).take 4=row67 z.val w a b
  q68 : (rows.getD (base+68) []).take 4=row68 z.val w a b c
  q69 : (rows.getD (base+69) []).take 3=row69 z.val w a b c d

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=15) :
    ∃ z w : Fin 19, ∃ a b c d : Fin 2, ActualTrace rows base z w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨y,z,A,B,C,D,prior⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have yval : y.val=15 := prior.second65_eq.trans hy
  have entry : (rows.getD (base+65) []).take 3=[5,15,z.val] := by
    simpa only [yval] using prior.prefix65
  have ports := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 3 0
  have raw65 : (rows.getD (base+65) []).take 4=[5,15,z.val,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,15,z.val,w0] := by rw [entry]; rfl
  have wb : w0≤18 := ports.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 4=[5,15,z.val,w.val] := raw65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 4 (by decide) hw4 4 (by decide)
  have q66 : (rows.getD (base+66) []).take 4=row66 z.val w a := by
    change (rows.getD (base+66) []).take 4=
      (step 65 ((rows.getD (base+65) []).take 4) a.val).take 4 at out65
    simpa only [q65,row66] using out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 4 (by decide) hw4 4 (by decide)
  have q67 : (rows.getD (base+67) []).take 4=row67 z.val w a b := by
    change (rows.getD (base+67) []).take 4=
      (step 66 ((rows.getD (base+66) []).take 4) b.val).take 4 at out66
    simpa only [q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 4 (by decide) hw4 4 (by decide)
  have q68 : (rows.getD (base+68) []).take 4=row68 z.val w a b c := by
    change (rows.getD (base+68) []).take 4=
      (step 67 ((rows.getD (base+67) []).take 4) c.val).take 4 at out67
    simpa only [q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 4 (by decide) hw4 3 (by decide)
  have q69 : (rows.getD (base+69) []).take 3=row69 z.val w a b c d := by
    change (rows.getD (base+69) []).take 3=
      (step 68 ((rows.getD (base+68) []).take 4) d.val).take 3 at out68
    simpa only [q68,row69] using out68
  exact ⟨z,w,a,b,c,d,{
    prior := ⟨y,z,A,B,C,D,prior⟩
    zval := prior.third65_eq
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q65 := q65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69 }⟩

private theorem selected_fifteen (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=15) :
    (z=9 ∨ z=14) ∧ a=(if z=9 then 1 else 0) ∧
    (z=14 → b=1) ∧ c=1 ∧ v=14 := by
  have choices : (z=9 ∧ a=1 ∧ c=1 ∧ v=14) ∨
      (z=14 ∧ a=0 ∧ b=1 ∧ c=1 ∧ v=14) := by
    subst y
    simpa [Terminal65Third.Selection] using h
  rcases choices with ⟨rfl,ha,hc,hv⟩ | ⟨rfl,ha,hb,hc,hv⟩
  · exact ⟨Or.inl rfl,ha,(by intro h; omega),hc,hv⟩
  · exact ⟨Or.inr rfl,ha,(fun _ => hb),hc,hv⟩

private theorem mode_one (u : Nat) (h : 10+4*u=14) : u=1 := by omega

private theorem high_values (z : Nat) (u a c : Fin 2)
    (hu : u.val=1) (h : z=1+10*u.val+4*a.val+2*c.val) :
    z∈[11,13,15,17] := by
  have ha : a.val=0 ∨ a.val=1 := by omega
  have hc : c.val=0 ∨ c.val=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases ha with ha | ha <;> rcases hc with hc | hc <;> omega

private theorem fifteen_mode (z u a c : Nat) (hc : c≤1)
    (hu : u=1) (hz : z=15) (h : z=1+10*u+4*a+2*c) : a=1 := by
  omega

private theorem moving68_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+68-1=base+67 ∧ (base+68+1)%240=base+69 ∧
    clock (base+68-1)=0 ∧ advance (base+68-1)≠1 ∧
    clock (base+68)=1 ∧ advance (base+68)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- Both high-cut hypotheses belong to the SAME actual68/69 edge.
The low port follows from the literal four-cell source for either exterior bit. -/
theorem caps_phase68_three_nine_five_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+68) []).take 4=[3,9,5,9])
    (h68 : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=1)
    (h69 : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=1) :
    False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  rcases moving68_phases base hb with ⟨previous,next,clockA,advanceA,clockB,advanceB⟩
  have edgeA := actual_edge width rows hc (base+67) (phase_lt base 67 hb (by decide))
  have next67 : (base+67+1)%240=base+68 := (phase_facts base 67 hb (by decide)).2.1
  rw [next67] at edgeA
  have edgeB' := actual_edge width rows hc (base+68) (phase_lt base 68 hb (by decide))
  rw [next] at edgeB'
  have ports := edge_ports width (base+68) _ _ edgeB'
  let l : Fin 2 := ⟨leftLow (base+68) (cut (base+68)),
    Nat.lt_succ_of_le (leftLow_le_one _ _)⟩
  have low : lowCarryAt (rows.getD (base+68) [])
      (leftLow (base+68) (cut (base+68))) 4=0 := by
    change (norm ((rows.getD (base+68) []).take 4) l.val).2=0
    rw [hentry]
    exact trap_low_port l
  have index : 3<(rows.getD (base+68) []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4
  have value68 : (rows.getD (base+68) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) hentry
  have previousDigit : highDigitAt (rows.getD (base+68) [])
      (scalarCarry (base+68)) 3=0 := by
    rw [highDigitAt_eq _ _ 3 index,value68,h68]
  exact MovingColumnTrap.moving_no_trap width (base+68)
    (rows.getD (base+67) []) (rows.getD (base+68) []) (rows.getD (base+69) [])
    (by simpa only [previous] using edgeA) edgeB'
    clockA advanceA clockB advanceB 4 (by decide) hw4 low h68
    (by simpa only [next] using h69) previousDigit

/-- The complete accepted65/69 histories, the actual four-cell trace and
the independent fourth inlets survive before the moving68 contradiction. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base z w a b c d
  later69 : ∃ u : Fin 2, ∃ v : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u v E F G H
  selected : Profile z.val w.val a.val b.val c.val d.val
    (row66 z.val w a) (row67 z.val w a b)
    (row68 z.val w a b c) (row69 z.val w a b c d)
  cut69_two_one : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1
  cut69_three_one : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=1

theorem caps_phase65_fifteen_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=15) :
    ∃ z w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base z w a b c d := by
  obtain ⟨z,w,a,b,c,d,p⟩ := actual_transport width rows hc base hb hy
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have yval : y.val=15 := prior.second65_eq.trans hy
  have vval : v.val=z.val := prior.third65_eq.trans p.zval.symm
  have chosen := selected_fifteen _ _ _ _ _ _ prior.selection yval
  rw [vval] at chosen
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=(if z.val=9 then 1 else 0) :=
    rec65.symm.trans (prior.carry65_eq.symm.trans chosen.2.1)
  have rec66 := actual_cut width rows hc (base+66)
    (phase_lt base 66 hb (by decide)) 3 hw4 _ p.q66 b p.bcut
  have middle : z.val=14 → ((row66 z.val w a).getD 3 0+b.val)/10=1 := by
    intro hz
    exact rec66.symm.trans (prior.carry66_eq.symm.trans (chosen.2.2.1 hz))
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 z.val w a b).getD 3 0+c.val)/10=1 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans chosen.2.2.2.1)
  obtain ⟨u,v69,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile
    width rows hc base hb
  have modeEq : 10+4*u.val=14 :=
    (take_value _ _ 3 1 (by decide) later.q69).symm.trans chosen.2.2.2.2
  have mode : u.val=1 := mode_one u.val modeEq
  have future := high_values v69.val u E G mode later.selected.1
  rw [later.zval,take_value _ _ 3 2 (by decide) p.q69] at future
  have image := certificate z.val w a b c d chosen.1 first middle last future
  have h69 : row69 z.val w a b c d=[12,14,15] := image.2.2.2.2.2.2
  have actual69 : (rows.getD (base+69) []).take 3=[12,14,15] := p.q69.trans h69
  have targetThird : v69.val=15 :=
    later.zval.trans (take_value _ _ 3 2 (by decide) actual69)
  have Eone := fifteen_mode v69.val u.val E.val G.val
    (Nat.le_of_lt_succ G.isLt) mode targetThird later.selected.1
  exact ⟨z,w,a,b,c,d,{
    trace := p
    later69 := ⟨u,v69,E,F,G,H,later⟩
    selected := image
    cut69_two_one := later.ucut.symm.trans mode
    cut69_three_one := later.acut.symm.trans Eone }⟩

theorem caps_phase65_fifteen_fourth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=15) :
    SourcePort ((rows.getD (base+65) []).getD 2 0)
      ((rows.getD (base+65) []).getD 3 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4)
      (highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4) ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1 ∧
    highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=1 ∧
    (rows.getD (base+67) []).take 4=[11,4,2,9] ∧
    (rows.getD (base+68) []).take 4=[3,9,5,9] ∧
    (rows.getD (base+69) []).take 3=[12,14,15] ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=1 := by
  obtain ⟨z,w,a,b,c,d,p⟩ := caps_phase65_fifteen_fourth_profile width rows hc base hb hy
  rcases source_ports z.val w.val a.val b.val c.val d.val _ _ _ _ p.selected with
    ⟨source,hc67,hc68,q67,q68,q69⟩
  rw [p.trace.zval,p.trace.wval,p.trace.acut,p.trace.bcut] at source
  exact ⟨source,p.trace.ccut.symm.trans hc67,p.trace.dcut.symm.trans hc68,
    p.trace.q67.trans q67,p.trace.q68.trans q68,p.trace.q69.trans q69,
    p.cut69_three_one⟩

/-- The whole second65=15 branch closes under the original caps/base
caller. No source width or high-cut premise is added. -/
theorem caps_phase65_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=15) : False := by
  obtain ⟨z,w,a,b,c,d,p⟩ := caps_phase65_fifteen_fourth_profile width rows hc base hb hy
  rcases source_ports z.val w.val a.val b.val c.val d.val _ _ _ _ p.selected with
    ⟨_,_,hd,_,q68,_⟩
  exact caps_phase68_three_nine_five_nine_excluded width rows hc base hb
    (p.trace.q68.trans q68) (p.trace.dcut.symm.trans hd) p.cut69_three_one

#print axioms caps_phase68_three_nine_five_nine_excluded
#print axioms caps_phase65_fifteen_fourth_profile
#print axioms caps_phase65_fifteen_fourth_ports
#print axioms caps_phase65_fifteen_excluded
end W20ScalarT240.Terminal65FifteenFourth
