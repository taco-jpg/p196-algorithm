import P196.W20ScalarT240.Terminal56SixSixteenSeventeenEighthActual
import P196.W20ScalarT240.Terminal69OneFourthActual

namespace W20ScalarT240.Terminal56SixSixteenSeventeenLater
open ExceptionalPrefix ColumnNormalization Terminal65ThirteenEightFourteenFifth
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

private theorem row66_eighteen : row66 18 1=[11,6,18,9,18] := by
  rfl

/-- Two literal row identities, with the actual66 inlet still free. -/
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

structure FutureProfile (rows : List (List Nat)) (base : Nat) : Prop where
  later65 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w a b c d ∧
    w.val=18 ∧ a.val=1 ∧ c.val=0 ∧ d.val=1
  later69 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w a b c d ∧ w.val=0
  q66 : (rows.getD (base+66) []).take 5=[11,6,18,9,18]
  q67 : (rows.getD (base+67) []).take 5=[11,8,15,9,9]
  q68 : (rows.getD (base+68) []).take 5=[3,18,10,9,9]
  q69 : (rows.getD (base+69) []).take 4=[12,10,1,0]
  cut67five : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0
  cut68five : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=1
  values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18]

private theorem attach_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (entry65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18])
    (high65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=1)
    (prior65 : ∃ w : Fin 19, ∃ a b c d : Fin 2,
      Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w a b c d) :
    FutureProfile rows base := by
  obtain ⟨w,A,B,C,D,p⟩ := prior65
  have w18 : w.val=18 := p.wval.trans (take_value _ _ 5 4 (by decide) entry65)
  have A1 : A.val=1 := p.acut.trans high65
  have ww : w=(18 : Fin 19) := Fin.ext w18
  have AA : A=(1 : Fin 2) := Fin.ext A1
  have q66 : (rows.getD (base+66) []).take 5=[11,6,18,9,18] := by
    have observed := p.q66
    rw [ww,AA,row66_eighteen] at observed
    exact observed
  have q67 : (rows.getD (base+67) []).take 5=[11,8,15,9,9] := by
    have observed := p.q67
    rw [ww,AA,row67_eighteen] at observed
    exact observed
  obtain ⟨v,a4,b4,c4,d4,old65⟩ := p.prior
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
  have entry69 : (rows.getD (base+69) []).take 3=[12,10,1] := by
    have observed := congrArg (List.take 3) q69
    simpa only [List.take_take] using observed
  obtain ⟨u,E,F,G,H,later⟩ :=
    Terminal69OneFourth.caps_phase69_one_fourth_profile width rows hc base hb entry69
  have u0 : u.val=0 := later.wval.trans (take_value _ _ 4 3 (by decide) q69)
  have selected73 : (Terminal69OneFourth.row73 u E F G H).getD 2 0∈[14,15,16,17,18] := by
    simpa [Terminal69OneFourth.Selected,u0] using later.selected
  have actual73 := take_value _ _ 3 2 (by decide) later.q73
  have values73 : (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18] := by
    rw [actual73]
    exact selected73
  exact {
    later65 := ⟨w,A,B,C,D,p,w18,A1,C0,D1⟩
    later69 := ⟨u,E,F,G,H,later,u0⟩
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    cut67five := p.ccut.symm.trans C0
    cut68five := p.dcut.symm.trans D1
    values73 := values73 }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSeventeenEighth.ActualProfile width rows base
  future : FutureProfile rows base

/-- Original17 keeps its complete incoming/eighth histories. The later65
actual66 cut5 and all four later69 cut4 inlets remain independent. -/
theorem caps_phase56_six_sixteen_seventeen_later_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ActualProfile width rows base := by
  have old := Terminal56SixSixteenSeventeenEighth.caps_phase56_six_sixteen_seventeen_eighth_profile
    width rows hc base hb h56 h16 h17
  obtain ⟨m,y,a,b,c,d,trace⟩ := old.trace
  have future := attach_future width rows hc base hb
    (Nat.le_trans (by decide : 5≤8) old.width_eight) old.q65 old.cut65five trace.later65
  exact ⟨old,future⟩

theorem caps_phase56_six_sixteen_seventeen_later_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    (rows.getD (base+69) []).take 4=[12,10,1,0] ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5=0 ∧
    highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5=1 ∧
    (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18] := by
  have p := caps_phase56_six_sixteen_seventeen_later_profile width rows hc base hb h56 h16 h17
  exact ⟨p.future.q69,p.future.cut67five,p.future.cut68five,p.future.values73⟩

theorem caps_phase56_six_sixteen_seventeen_seventy_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    (rows.getD (base+73) []).getD 2 0∈[14,15,16,17,18] :=
  (caps_phase56_six_sixteen_seventeen_later_profile width rows hc base hb h56 h16 h17).future.values73

#print axioms caps_phase56_six_sixteen_seventeen_later_profile
#print axioms caps_phase56_six_sixteen_seventeen_later_ports
#print axioms caps_phase56_six_sixteen_seventeen_seventy_three_values
end W20ScalarT240.Terminal56SixSixteenSeventeenLater
