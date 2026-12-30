import P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal65SeventeenFourth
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

private theorem selected_eleven (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=17) (hz : z=11) :
    a=1 ∧ c=1 ∧ v=10 := by
  subst y
  subst z
  simpa [Terminal65Third.Selection] using h

private theorem selected_seventeen (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=17) (hz : z=17) :
    a=0 ∧ c=1 ∧ v=14 := by
  subst y
  subst z
  simpa [Terminal65Third.Selection] using h

structure ActualTrace (rows : List (List Nat)) (base z : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ y v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y v A B C D
  wval : w.val=(rows.getD (base+65) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 4
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 4
  q65 : (rows.getD (base+65) []).take 4=[5,17,z,w.val]
  q66 : (rows.getD (base+66) []).take 4=row66 z w a
  q67 : (rows.getD (base+67) []).take 4=row67 z w a b
  q68 : (rows.getD (base+68) []).take 4=row68 z w a b c
  q69 : (rows.getD (base+69) []).take 3=row69 z w a b c d

private theorem actual_transport
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z : Nat) (hentry : (rows.getD (base+65) []).take 3=[5,17,z]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualTrace rows base z w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  obtain ⟨y,v,A,B,C,D,prior⟩ := Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have ports := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 3 0
  have raw65 : (rows.getD (base+65) []).take 4=[5,17,z,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,17,z,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := ports.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 4=[5,17,z,w.val] := raw65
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


structure ElevenActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base 11 w a b c d
  later69 : ∃ u : Fin 2, ∃ v : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u v E F G H
  selected : ElevenSource w.val a.val c.val ((row69 11 w a b c d).getD 2 0)
  cut69two : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=0

theorem caps_phase65_seventeen_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,11]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ElevenActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb 11 hentry
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=17 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have hv : v.val=11 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  have selected := selected_eleven _ _ _ _ _ _ prior.selection hy hv
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=1 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected.1)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 11 w a b).getD 3 0+c.val)/10=1 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans selected.2.1)
  obtain ⟨u,k,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have pair : 10+4*u.val=10 :=
    (take_value _ _ 3 1 (by decide) later.q69).symm.trans selected.2.2
  have mode : u.val=0 := by omega
  have formula := later.selected.1
  rw [mode,later.zval,take_value _ _ 3 2 (by decide) p.q69] at formula
  have future : (row69 11 w a b c d).getD 2 0∈[1,3,5,7] := by
    have eb := E.isLt
    have gb := G.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have image := eleven_image w a b c d first last future
  exact ⟨w,a,b,c,d,{
    trace := p
    later69 := ⟨u,k,E,F,G,H,later⟩
    selected := image
    cut69two := later.ucut.symm.trans mode }⟩

theorem caps_phase65_seventeen_eleven_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,11]) :
    (rows.getD (base+65) []).getD 3 0∈[12,13,16,17,18] := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_seventeen_eleven_profile width rows hc base hb hentry
  have values := eleven_values w.val a.val c.val _ p.selected
  simpa only [p.trace.wval] using values

#print axioms caps_phase65_seventeen_eleven_profile
#print axioms caps_phase65_seventeen_eleven_fourth_values

structure SeventeenActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  trace : ActualTrace rows base 17 w a b c d
  later69 : ∃ u : Fin 2, ∃ v : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Third.ActualProfile rows base u v E F G H
  selected : SeventeenSource w.val a.val c.val d.val ((row69 17 w a b c d).getD 2 0) ∧
    (((row69 17 w a b c d).getD 2 0=15) →
      row68 17 w a b c=[3,18,5,9] ∧ d.val=1)
  cut69two : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1

theorem caps_phase65_seventeen_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,17]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, SeventeenActualProfile rows base w a b c d := by
  obtain ⟨w,a,b,c,d,p⟩ := actual_transport width rows hc base hb 17 hentry
  obtain ⟨y,v,A,B,C,D,prior⟩ := p.prior
  have hy : y.val=17 := prior.second65_eq.trans (take_value _ _ 3 1 (by decide) hentry)
  have hv : v.val=17 := prior.third65_eq.trans (take_value _ _ 3 2 (by decide) hentry)
  have selected := selected_seventeen _ _ _ _ _ _ prior.selection hy hv
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 3 hw4 _ p.q65 a p.acut
  have first : (w.val+a.val)/10=0 :=
    rec65.symm.trans (prior.carry65_eq.symm.trans selected.1)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 3 hw4 _ p.q67 c p.ccut
  have last : ((row67 17 w a b).getD 3 0+c.val)/10=1 :=
    rec67.symm.trans (prior.carry67_eq.symm.trans selected.2.1)
  obtain ⟨u,k,E,F,G,H,later⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have pair : 10+4*u.val=14 :=
    (take_value _ _ 3 1 (by decide) later.q69).symm.trans selected.2.2
  have mode : u.val=1 := by omega
  have formula := later.selected.1
  rw [mode,later.zval,take_value _ _ 3 2 (by decide) p.q69] at formula
  have future : (row69 17 w a b c d).getD 2 0∈[11,13,15,17] := by
    have eb := E.isLt
    have gb := G.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have image := seventeen_image w a b c d first last future
  exact ⟨w,a,b,c,d,{
    trace := p
    later69 := ⟨u,k,E,F,G,H,later⟩
    selected := image
    cut69two := later.ucut.symm.trans mode }⟩

theorem caps_phase65_seventeen_seventeen_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 3=[5,17,17]) :
    (rows.getD (base+65) []).getD 3 0∈[2,3,7,8] := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase65_seventeen_seventeen_profile width rows hc base hb hentry
  have values := seventeen_values w.val a.val c.val d.val _ p.selected.1
  simpa only [p.trace.wval] using values

#print axioms caps_phase65_seventeen_seventeen_profile
#print axioms caps_phase65_seventeen_seventeen_fourth_values
end W20ScalarT240.Terminal65SeventeenFourth
