import P196.W20ScalarT240.Terminal65ThirteenFourFourthAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual

namespace W20ScalarT240.Terminal65ThirteenFourFourth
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y z A B C D
  wval : w.val=(rows.getD (base+65) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4
  q65 : (rows.getD (base+65) []).take 4=[5,13,4,w.val]
  q66 : (rows.getD (base+66) []).take 4=row66 w a
  q67 : (rows.getD (base+67) []).take 4=row67 w a b
  cut65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3=0
  cut66 : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 3=0
  cut67 : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 3=0
  link65 : (w.val+a.val)/10=0
  link66 : ((row66 w a).getD 3 0+b.val)/10=0
  link67 : ((row67 w a b).getD 3 0+c.val)/10=0
  fourth_zero : w.val=0
  first_zero : a.val=0
  last_zero : c.val=0
  literal66 : (rows.getD (base+66) []).take 4=[11,6,9,0]
  literal67 : (rows.getD (base+67) []).take 4=[11,8,15,9]

/-- The original caps caller supplies width and the accepted third profile.
All three cut4 witnesses are obtained from the same actual row edges. -/
theorem caps_phase65_thirteen_four_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,4]) :
    ∃ w : Fin 19, ∃ a b c : Fin 2, ActualProfile rows base w a b c := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨y,z,A,B,C,D,p⟩ := Terminal65Third.caps_phase65_third_profile
    width rows hc base hb
  have yy : y.val=13 := p.second65_eq.trans
    (take_value _ [5,13,4] 3 1 (by decide) hentry)
  have zz : z.val=4 := p.third65_eq.trans
    (take_value _ [5,13,4] 3 2 (by decide) hentry)
  have ports := selected_four_ports A.val B.val C.val _
    (by simpa only [yy,zz] using p.selection)
  have cut65 : highCarryAt (rows.getD (base+65) [])
      (scalarCarry (base+65)) 3=0 := p.carry65_eq.symm.trans ports.1
  have cut66 : highCarryAt (rows.getD (base+66) [])
      (scalarCarry (base+66)) 3=0 := p.carry66_eq.symm.trans ports.2.1
  have cut67 : highCarryAt (rows.getD (base+67) [])
      (scalarCarry (base+67)) 3=0 := p.carry67_eq.symm.trans ports.2.2
  have source := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 3 0
  have raw65 : (rows.getD (base+65) []).take 4=[5,13,4,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [source.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,13,4,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := source.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 4=[5,13,4,w.val] := raw65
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
  obtain ⟨c,ccut,_out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 4 (by decide) hw4 4 (by decide)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ q65 a acut
  have link65 : (w.val+a.val)/10=0 := rec65.symm.trans cut65
  have rec66 := actual_cut width rows hc (base+66)
    (phase_lt base 66 hb (by decide)) 3 hw4 _ q66 b bcut
  have link66 : ((row66 w a).getD 3 0+b.val)/10=0 := rec66.symm.trans cut66
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ q67 c ccut
  have link67 : ((row67 w a b).getD 3 0+c.val)/10=0 := rec67.symm.trans cut67
  obtain ⟨wzero,azero,czero,literal66,literal67⟩ := certificate w a b c link65 link66 link67
  exact ⟨w,a,b,c,{
    prior := ⟨y,z,A,B,C,D,p⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    q65 := q65
    q66 := q66
    q67 := q67
    cut65 := cut65
    cut66 := cut66
    cut67 := cut67
    link65 := link65
    link66 := link66
    link67 := link67
    fourth_zero := wzero
    first_zero := azero
    last_zero := czero
    literal66 := q66.trans literal66
    literal67 := q67.trans literal67 }⟩

theorem caps_phase65_thirteen_four_fourth_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,4]) :
    (rows.getD (base+65) []).getD 3 0=0 := by
  obtain ⟨w,a,b,c,p⟩ := caps_phase65_thirteen_four_fourth_profile width rows hc base hb hentry
  exact p.wval.symm.trans p.fourth_zero

#print axioms caps_phase65_thirteen_four_fourth_profile
#print axioms caps_phase65_thirteen_four_fourth_zero
end W20ScalarT240.Terminal65ThirteenFourFourth
