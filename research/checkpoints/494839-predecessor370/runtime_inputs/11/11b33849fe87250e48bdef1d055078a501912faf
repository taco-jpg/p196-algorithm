import P196.W20ScalarT240.Terminal65ThirteenNextAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal65ThirteenNext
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

private theorem selected_eight (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=13) (hz : z=8) :
    a=1 ∧ c=0 := by
  subst y
  subst z
  have p : a=1 ∧ c=0 ∧ v=10 := by simpa [Terminal65Third.Selection] using h
  exact ⟨p.1,p.2.1⟩

private theorem selected_six (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=13) (hz : z=6) :
    a=0 := by
  subst y
  subst z
  have p : a=0 ∧ c=1 ∧ v=10 := by simpa [Terminal65Third.Selection] using h
  exact p.1

private theorem disjoint_values (z : Nat) (h : z∈[8,9])
    (hnew : z∈[1,3,5,7,11,13,15,17]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp at hnew

structure ActualTrace (rows : List (List Nat)) (base z : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ y v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y v A B C D
  wval : w.val=(rows.getD (base+65) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4
  q65 : (rows.getD (base+65) []).take 4=[5,13,z,w.val]
  q66 : (rows.getD (base+66) []).take 4=row66 z w a
  q67 : (rows.getD (base+67) []).take 4=row67 z w a b
  q68 : (rows.getD (base+68) []).take 4=row68 z w a b c
  q69 : (rows.getD (base+69) []).take 3=row69 z w a b c d

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hentry : (rows.getD (base+65) []).take 3=[5,13,z]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualTrace rows base z w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨y,v,A,B,C,D,prior⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have ports := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 3 0
  have raw65 : (rows.getD (base+65) []).take 4=[5,13,z,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,13,z,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := ports.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 4=[5,13,z,w.val] := raw65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 4 (by decide) hw4 4 (by decide)
  have q66 : (rows.getD (base+66) []).take 4=row66 z w a := by
    change (rows.getD (base+66) []).take 4=
      (step 65 ((rows.getD (base+65) []).take 4) a.val).take 4 at out65
    simpa only [q65,row66] using out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 4 (by decide) hw4 4 (by decide)
  have q67 : (rows.getD (base+67) []).take 4=row67 z w a b := by
    change (rows.getD (base+67) []).take 4=
      (step 66 ((rows.getD (base+66) []).take 4) b.val).take 4 at out66
    simpa only [q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 4 (by decide) hw4 4 (by decide)
  have q68 : (rows.getD (base+68) []).take 4=row68 z w a b c := by
    change (rows.getD (base+68) []).take 4=
      (step 67 ((rows.getD (base+67) []).take 4) c.val).take 4 at out67
    simpa only [q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 4 (by decide) hw4 3 (by decide)
  have q69 : (rows.getD (base+69) []).take 3=row69 z w a b c d := by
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

private theorem one_modes (z u a c : Nat)
    (hz : z=1) (h : z=1+10*u+4*a+2*c) : u=0 ∧ a=0 ∧ c=0 := by
  omega

/-- Both actual histories, all65..68 fourth cuts, and the entire
selected local continuation remain tied to the original rows. -/
structure EightActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base 8 w a b c d
  later69 : ∃ u : Fin 2, ∃ z : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u z E F G H
  selected : EightProfile w.val a.val b.val c.val d.val
    (row66 8 w a) (row67 8 w a b) (row68 8 w a b c) (row69 8 w a b c d)
  cut69_zero : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0
  cut71_zero : highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3=0

theorem caps_phase65_thirteen_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,8]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, EightActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb 8 hentry
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=13 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have hv : v.val=8 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  have selected := selected_eight _ _ _ _ _ _ prior.selection hy hv
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=1 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected.1)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 8 w a b).getD 3 0+c.val)/10=0 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans selected.2)
  obtain ⟨u,z,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have future := Terminal69Third.selected_values u E G z.val later.selected.1
  rw [later.zval,take_value _ _ 3 2 (by decide) p.q69] at future
  have image := eight_image w a b c d first last future
  have q69 : (rows.getD (base+69) []).take 3=[12,10,1] :=
    p.q69.trans image.2.2.2.2.2
  have hz : z.val=1 := later.zval.trans (take_value _ _ 3 2 (by decide) q69)
  have modes := one_modes z.val u.val E.val G.val hz later.selected.1
  exact ⟨w,a,b,c,d,{
    trace := p
    later69 := ⟨u,z,E,F,G,H,later⟩
    selected := image
    cut69_zero := later.acut.symm.trans modes.2.1
    cut71_zero := later.ccut.symm.trans modes.2.2 }⟩

theorem caps_phase65_thirteen_eight_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,13,8]) :
    ((((rows.getD (base+65) []).getD 3 0=9 ∨
        (rows.getD (base+65) []).getD 3 0=14) ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1 ∧
       highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4=1) ∨
     ((rows.getD (base+65) []).getD 3 0=10 ∧
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0)) ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=0 ∧
    highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4=1 ∧
    (rows.getD (base+69) []).take 3=[12,10,1] ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3=0 ∧
    highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3=0 := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_thirteen_eight_profile width rows hc base hb hentry
  have source := eight_source_ports _ _ _ _ p.selected.1
  have joined :
      ((((rows.getD (base+65) []).getD 3 0=9 ∨
          (rows.getD (base+65) []).getD 3 0=14) ∧
         highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1 ∧
         highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4=1) ∨
       ((rows.getD (base+65) []).getD 3 0=10 ∧
         highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0)) := by
    simpa only [p.trace.wval,p.trace.acut,p.trace.bcut] using source
  exact ⟨joined,p.trace.ccut.symm.trans p.selected.2.1,
    p.trace.dcut.symm.trans p.selected.2.2.1,
    p.trace.q69.trans p.selected.2.2.2.2.2,p.cut69_zero,p.cut71_zero⟩

theorem caps_phase65_thirteen_six_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 4=[5,13,6,9]) : False := by
  have entry3 : (rows.getD (base+65) []).take 3=[5,13,6] := by
    have cropped := congrArg (List.take 3) hentry
    simpa only [List.take_take] using cropped
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb 6 entry3
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=13 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) entry3)
  have hv : v.val=6 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) entry3)
  have selected := selected_six _ _ _ _ _ _ prior.selection hy hv
  have hw : w.val=9 := p.wval.trans (take_value _ _ 4 3 (by decide) hentry)
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=0 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected)
  have image := six_nine_image w a b c d hw first
  have later := Terminal69Third.caps_phase69_third_values width rows hc base hb
  rw [take_value _ _ 3 2 (by decide) p.q69] at later
  exact disjoint_values _ image.2.2.2.2 later

#print axioms caps_phase65_thirteen_eight_profile
#print axioms caps_phase65_thirteen_eight_ports
#print axioms caps_phase65_thirteen_six_nine_excluded
end W20ScalarT240.Terminal65ThirteenNext
