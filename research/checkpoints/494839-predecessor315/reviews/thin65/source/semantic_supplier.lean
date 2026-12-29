import P196.W20ScalarT240.Terminal65ThirteenSevenFourthAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal69ThirdActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal65ThirteenSevenFourth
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

structure ActualTrace (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ y v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y v A B C D
  wval : w.val=(rows.getD (base+65) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4
  q65 : (rows.getD (base+65) []).take 4=[5,13,7,w.val]
  q66 : (rows.getD (base+66) []).take 4=row66 w a
  q67 : (rows.getD (base+67) []).take 4=row67 w a b
  q68 : (rows.getD (base+68) []).take 4=row68 w a b c
  q69 : (rows.getD (base+69) []).take 3=row69 w a b c d

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,7]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualTrace rows base w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨y,v,A,B,C,D,prior⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have ports := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 3 0
  have raw65 : (rows.getD (base+65) []).take 4=[5,13,7,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,13,7,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := ports.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 4=[5,13,7,w.val] := raw65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 4 (by decide) hw4 4 (by decide)
  have q66 : (rows.getD (base+66) []).take 4=row66 w a := by
    change (rows.getD (base+66) []).take 4=
      (step 65 ((rows.getD (base+65) []).take 4) a.val).take 4 at out65
    simpa only [q65,row66] using out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 4 (by decide) hw4 4 (by decide)
  have q67 : (rows.getD (base+67) []).take 4=row67 w a b := by
    change (rows.getD (base+67) []).take 4=
      (step 66 ((rows.getD (base+66) []).take 4) b.val).take 4 at out66
    simpa only [q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 4 (by decide) hw4 4 (by decide)
  have q68 : (rows.getD (base+68) []).take 4=row68 w a b c := by
    change (rows.getD (base+68) []).take 4=
      (step 67 ((rows.getD (base+67) []).take 4) c.val).take 4 at out67
    simpa only [q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 4 (by decide) hw4 3 (by decide)
  have q69 : (rows.getD (base+69) []).take 3=row69 w a b c d := by
    change (rows.getD (base+69) []).take 3=
      (step 68 ((rows.getD (base+68) []).take 4) d.val).take 3 at out68
    simpa only [q68,row69] using out68
  exact ⟨w,a,b,c,d,{
    prior := ⟨y,v,A,B,C,D,prior⟩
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


private theorem selected_seven (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=13) (hz : z=7) :
    a=0 ∧ c=1 ∧ v=14 := by
  subst y
  subst z
  simpa [Terminal65Third.Selection] using h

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

private theorem final_modes (z u a c : Nat) (hu : u=1)
    (hz : z=11 ∨ z=13) (h : z=1+10*u+4*a+2*c) :
    a=0 ∧ z=11+2*c := by
  omega

private theorem moving68_phases (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+68-1=base+67 ∧ (base+68+1)%240=base+69 ∧
    clock (base+68-1)=0 ∧ advance (base+68-1)≠1 ∧
    clock (base+68)=1 ∧ advance (base+68)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

/-- The two cut hypotheses belong to the same actual68/69 edge.
The accepted moving trap supplies the common scalar-exit contradiction. -/
theorem caps_phase68_three_eighteen_five_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+68) []).take 4=[3,18,5,9])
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
    rfl
  exact MovingColumnTrap.moving_no_trap width (base+68)
    (rows.getD (base+67) []) (rows.getD (base+68) []) (rows.getD (base+69) [])
    (by simpa only [previous] using edgeA) edgeB'
    clockA advanceA clockB advanceB 4 (by decide) hw4 low h68
    (by simpa only [next] using h69) previousDigit

/-- Both complete accepted65/69 histories and every actual65..68
fourth inlet are retained in the surviving profile. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base w a b c d
  later69 : ∃ u : Fin 2, ∃ z : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u z E F G H
  selected : Profile w.val a.val c.val
    (row66 w a) (row67 w a b) (row68 w a b c) (row69 w a b c d)
  cut69_two_one : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1
  cut69_three_zero : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0

theorem caps_phase65_thirteen_seven_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,7]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb hentry
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=13 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have hv : v.val=7 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  have selected := selected_seven _ _ _ _ _ _ prior.selection hy hv
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=0 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected.1)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 w a b).getD 3 0+c.val)/10=1 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans selected.2.1)
  obtain ⟨u,z,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have modeEq : 10+4*u.val=14 :=
    (take_value _ _ 3 1 (by decide) later.q69).symm.trans selected.2.2
  have mode : u.val=1 := mode_one u.val modeEq
  have future := high_values z.val u E G mode later.selected.1
  rw [later.zval,take_value _ _ 3 2 (by decide) p.q69] at future
  have image := certificate w a b c d first last future
  have good : Profile w.val a.val c.val
      (row66 w a) (row67 w a b) (row68 w a b c) (row69 w a b c d) := by
    rcases image with good | bad
    · exact good
    · rcases bad with ⟨_,_,hd,_,_,q68,q69⟩
      have actual68 : (rows.getD (base+68) []).take 4=[3,18,5,9] :=
        p.q68.trans q68
      have actual69 : (rows.getD (base+69) []).take 3=[12,14,15] :=
        p.q69.trans q69
      have hz : z.val=15 := later.zval.trans (take_value _ _ 3 2 (by decide) actual69)
      have Eone := fifteen_mode z.val u.val E.val G.val
        (Nat.le_of_lt_succ G.isLt) mode hz later.selected.1
      exact False.elim (caps_phase68_three_eighteen_five_nine_excluded
        width rows hc base hb actual68 (p.dcut.symm.trans hd) (later.acut.symm.trans Eone))
  have chosen := profile_ports _ _ _ _ _ _ _ good
  have zvalues : z.val=11 ∨ z.val=13 := by
    rcases chosen.2.2 with h | h
    · exact Or.inl (later.zval.trans (take_value _ _ 3 2 (by decide) (p.q69.trans h)))
    · exact Or.inr (later.zval.trans (take_value _ _ 3 2 (by decide) (p.q69.trans h)))
  have modes := final_modes z.val u.val E.val G.val mode zvalues later.selected.1
  exact ⟨w,a,b,c,d,{
    trace := p
    later69 := ⟨u,z,E,F,G,H,later⟩
    selected := good
    cut69_two_one := later.ucut.symm.trans mode
    cut69_three_zero := later.acut.symm.trans modes.1 }⟩

theorem caps_phase65_thirteen_seven_fourth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,7]) :
    (((rows.getD (base+65) []).getD 3 0=3 ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0) ∨
     ((rows.getD (base+65) []).getD 3 0=7 ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1) ∨
     ((rows.getD (base+65) []).getD 3 0=3 ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1) ∨
     ((rows.getD (base+65) []).getD 3 0=8 ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0)) ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1 ∧
    ((rows.getD (base+69) []).take 3=[12,14,11] ∨
     (rows.getD (base+69) []).take 3=[12,14,13]) ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0 := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_thirteen_seven_fourth_profile
    width rows hc base hb hentry
  have chosen := profile_ports _ _ _ _ _ _ _ p.selected
  have source := chosen.1
  rw [p.trace.wval,p.trace.acut] at source
  have future :
      (rows.getD (base+69) []).take 3=[12,14,11] ∨
      (rows.getD (base+69) []).take 3=[12,14,13] := by
    rcases chosen.2.2 with h | h
    · exact Or.inl (p.trace.q69.trans h)
    · exact Or.inr (p.trace.q69.trans h)
  exact ⟨source,p.trace.ccut.symm.trans chosen.2.1,future,
    p.cut69_two_one,p.cut69_three_zero⟩

#print axioms caps_phase68_three_eighteen_five_nine_excluded
#print axioms caps_phase65_thirteen_seven_fourth_profile
#print axioms caps_phase65_thirteen_seven_fourth_ports
end W20ScalarT240.Terminal65ThirteenSevenFourth
