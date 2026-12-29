import P196.W20ScalarT240.Terminal65ThirteenEightFourteenFifthAlgebra
import P196.W20ScalarT240.Terminal65ThirteenNextActual

namespace W20ScalarT240.Terminal65ThirteenEightFourteenFifth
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
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ v : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenNext.EightActualProfile rows base v A B C D
  wval : w.val=(rows.getD (base+65) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5
  bcut : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 5
  ccut : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 5
  dcut : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 5
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,14,w.val]
  q66 : (rows.getD (base+66) []).take 5=row66 w a
  q67 : (rows.getD (base+67) []).take 5=row67 w a b
  q68 : (rows.getD (base+68) []).take 5=row68 w a b c
  q69 : (rows.getD (base+69) []).take 4=row69 w a b c d
  selected : w.val∈[16,17,18]

theorem caps_phase65_thirteen_eight_fourteen_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 4=[5,13,8,14]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have entry3 : (rows.getD (base+65) []).take 3=[5,13,8] := by
    have cropped := congrArg (List.take 3) hentry
    simpa only [List.take_take] using cropped
  obtain ⟨v,A,B,C,D,prior⟩ :=
    Terminal65ThirteenNext.caps_phase65_thirteen_eight_profile width rows hc base hb entry3
  have hv : v.val=14 := prior.trace.wval.trans (take_value _ _ 4 3 (by decide) hentry)
  have modes := Terminal65ThirteenNext.eight_source_ports _ _ _ _ prior.selected.1
  have AB : A.val=1 ∧ B.val=1 := by
    rcases modes with good | other
    · exact good.2
    · omega
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let w0 := (rows.getD (base+65) []).getD 4 0
  have raw65 : (rows.getD (base+65) []).take 5=[5,13,8,14,w0] := by
    calc
      _ = (rows.getD (base+65) []).take 4 ++ [w0] :=
        take_succ_getD _ 4 (by
          rw [ports65.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [5,13,8,14,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := ports65.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw65]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q65 : (rows.getD (base+65) []).take 5=[5,13,8,14,w.val] := raw65
  obtain ⟨a,acut,out65⟩ := actual_forward width rows hc base hb
    65 (by decide) 5 (by decide) hw5 5 (by decide)
  have q66 : (rows.getD (base+66) []).take 5=row66 w a := by
    change (rows.getD (base+66) []).take 5=
      (step 65 ((rows.getD (base+65) []).take 5) a.val).take 5 at out65
    simpa only [q65,row66] using out65
  obtain ⟨b,bcut,out66⟩ := actual_forward width rows hc base hb
    66 (by decide) 5 (by decide) hw5 5 (by decide)
  have q67 : (rows.getD (base+67) []).take 5=row67 w a b := by
    change (rows.getD (base+67) []).take 5=
      (step 66 ((rows.getD (base+66) []).take 5) b.val).take 5 at out66
    simpa only [q66,row67] using out66
  obtain ⟨c,ccut,out67⟩ := actual_forward width rows hc base hb
    67 (by decide) 5 (by decide) hw5 5 (by decide)
  have q68 : (rows.getD (base+68) []).take 5=row68 w a b c := by
    change (rows.getD (base+68) []).take 5=
      (step 67 ((rows.getD (base+67) []).take 5) c.val).take 5 at out67
    simpa only [q67,row68] using out67
  obtain ⟨d,dcut,out68⟩ := actual_forward width rows hc base hb
    68 (by decide) 5 (by decide) hw5 4 (by decide)
  have q69 : (rows.getD (base+69) []).take 4=row69 w a b c d := by
    change (rows.getD (base+69) []).take 4=
      (step 68 ((rows.getD (base+68) []).take 5) d.val).take 4 at out68
    simpa only [q68,row69] using out68
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 4 hw5 _ q65 a acut
  have first : (w.val+a.val)/10=1 :=
    rec65.symm.trans (prior.trace.acut.symm.trans AB.1)
  have rec66 := actual_cut width rows hc (base+66)
    (phase_lt base 66 hb (by decide)) 4 hw5 _ q66 b bcut
  have second : ((row66 w a).getD 4 0+b.val)/10=1 :=
    rec66.symm.trans (prior.trace.bcut.symm.trans AB.2)
  have rec67 := actual_cut width rows hc (base+67)
    (phase_lt base 67 hb (by decide)) 4 hw5 _ q67 c ccut
  have third : ((row67 w a b).getD 4 0+c.val)/10=0 :=
    rec67.symm.trans (prior.trace.ccut.symm.trans prior.selected.2.1)
  have rec68 := actual_cut width rows hc (base+68)
    (phase_lt base 68 hb (by decide)) 4 hw5 _ q68 d dcut
  have fourth : ((row68 w a b c).getD 4 0+d.val)/10=1 :=
    rec68.symm.trans (prior.trace.dcut.symm.trans prior.selected.2.2.1)
  have actual69 : (rows.getD (base+69) []).take 3=[12,10,1] :=
    prior.trace.q69.trans prior.selected.2.2.2.2.2
  have reduced69 : (rows.getD (base+69) []).take 3=(row69 w a b c d).take 3 := by
    have cropped := congrArg (List.take 3) q69
    simpa only [List.take_take] using cropped
  have future : (row69 w a b c d).take 3=[12,10,1] := reduced69.symm.trans actual69
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  have index69 : 3<(rows.getD (base+69) []).length := by
    rw [ports69.1]
    omega
  have rec69 := highCarryAt_eq (rows.getD (base+69) []) (scalarCarry (base+69)) 3 index69
  rw [prior.cut69_zero] at rec69
  have bound69 : (rows.getD (base+69) []).getD 3 0≤9 := by omega
  rw [take_value _ _ 4 3 (by decide) q69] at bound69
  have selected := certificate w a b c d first second third fourth future bound69
  exact ⟨w,a,b,c,d,{
    prior := ⟨v,A,B,C,D,prior⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q65 := q65
    q66 := q66
    q67 := q67
    q68 := q68
    q69 := q69
    selected := selected }⟩

theorem caps_phase65_thirteen_eight_fourteen_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 4=[5,13,8,14]) :
    (rows.getD (base+65) []).getD 4 0∈[16,17,18] := by
  obtain ⟨w,a,b,c,d,p⟩ :=
    caps_phase65_thirteen_eight_fourteen_fifth_profile width rows hc base hb hentry
  simpa only [p.wval] using p.selected

theorem caps_phase65_thirteen_eight_fourteen_fifth_ge_sixteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+65) []).take 4=[5,13,8,14]) :
    16≤(rows.getD (base+65) []).getD 4 0 := by
  have values := caps_phase65_thirteen_eight_fourteen_fifth_values width rows hc base hb hentry
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

#print axioms caps_phase65_thirteen_eight_fourteen_fifth_profile
#print axioms caps_phase65_thirteen_eight_fourteen_fifth_values
#print axioms caps_phase65_thirteen_eight_fourteen_fifth_ge_sixteen
end W20ScalarT240.Terminal65ThirteenEightFourteenFifth
