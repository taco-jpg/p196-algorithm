import P196.W20ScalarT240.Terminal69ThirdAlgebra
import P196.W20ScalarT240.Terminal69TwoActual
import P196.W20ScalarT240.Terminal73PairFrom72Actual

namespace W20ScalarT240.Terminal69Third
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

private theorem pair_mode (y u v : Nat) (h : Terminal69Two.Selection y u v) :
    y=10+4*u := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

/-- The complete accepted pair history and all four new cut3 inlets
refer to the original rows. In particular, b and d are never replaced
by chosen bits when the two cut2/cut3 identifications are obtained. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ y : Fin 19, ∃ B C D : Fin 2,
    Terminal69Two.ActualProfile rows base y u B C D
  ucut : u.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2
  zval : z.val=(rows.getD (base+69) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 3
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 3
  q69 : (rows.getD (base+69) []).take 3=[12,10+4*u.val,z.val]
  q70 : (rows.getD (base+70) []).take 3=row70 u z a
  q71 : (rows.getD (base+71) []).take 3=row71 u z a b
  q72 : (rows.getD (base+72) []).take 3=row72 u z a b c
  q73 : (rows.getD (base+73) []).take 2=row73 u z a b c d
  actual73 : (rows.getD (base+73) []).take 2=[11,12]
  link69 : (z.val+a.val)/10=u.val
  link71 : ((row71 u z a b).getD 2 0+c.val)/10=0
  selected : Profile u.val z.val a.val b.val c.val d.val
    (row70 u z a) (row71 u z a b) (row72 u z a b c) (row73 u z a b c d)
  literal70 : (rows.getD (base+70) []).take 3=[5,1+9*u.val,3+9*a.val+4*c.val]
  literal71 : (rows.getD (base+71) []).take 3=[13,6,4+4*c.val]
  literal72 : (rows.getD (base+72) []).take 3=[7,13,8+9*c.val]
  cut70_eq_a : highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 2=a.val
  cut72_eq_c : highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 2=c.val

theorem caps_phase69_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile rows base u z a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨y,u,B,C,D,prior⟩ := Terminal69Two.caps_phase69_two_profile width rows hc base hb
  have mode : y.val=10+4*u.val := pair_mode _ _ _ prior.selection
  have ports := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let z0 := (rows.getD (base+69) []).getD 2 0
  have raw69 : (rows.getD (base+69) []).take 3=[12,10+4*u.val,z0] := by
    calc
      _ = (rows.getD (base+69) []).take 2 ++ [z0] :=
        take_succ_getD _ 2 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3)
      _ = [12,10+4*u.val,z0] := by rw [prior.prefix69,mode]; rfl
  have zb : z0≤18 := ports.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw69]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q69 : (rows.getD (base+69) []).take 3=[12,10+4*u.val,z.val] := raw69
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 3 (by decide) hw3 3 (by decide)
  have q70 : (rows.getD (base+70) []).take 3=row70 u z a := by
    change (rows.getD (base+70) []).take 3=
      (step 69 ((rows.getD (base+69) []).take 3) a.val).take 3 at out69
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 3 (by decide) hw3 3 (by decide)
  have q71 : (rows.getD (base+71) []).take 3=row71 u z a b := by
    change (rows.getD (base+71) []).take 3=
      (step 70 ((rows.getD (base+70) []).take 3) b.val).take 3 at out70
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 3 (by decide) hw3 3 (by decide)
  have q72 : (rows.getD (base+72) []).take 3=row72 u z a b c := by
    change (rows.getD (base+72) []).take 3=
      (step 71 ((rows.getD (base+71) []).take 3) c.val).take 3 at out71
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 3 (by decide) hw3 2 (by decide)
  have q73 : (rows.getD (base+73) []).take 2=row73 u z a b c d := by
    change (rows.getD (base+73) []).take 2=
      (step 72 ((rows.getD (base+72) []).take 3) d.val).take 2 at out72
    simpa only [q72,row73] using out72
  have actual73 := Terminal73PairFrom72.caps_pair73_eq12 width rows hc base hb hw3
  have rec69 := actual_cut width rows hc (base+69)
    (phase_lt base 69 hb (by decide)) 2 hw3 _ q69 a acut
  have link69 : (z.val+a.val)/10=u.val := rec69.symm.trans prior.carry69_eq.symm
  have rec71 := actual_cut width rows hc (base+71)
    (phase_lt base 71 hb (by decide)) 2 hw3 _ q71 c ccut
  have link71 : ((row71 u z a b).getD 2 0+c.val)/10=0 :=
    rec71.symm.trans (prior.carry71_eq.symm.trans prior.carry71_zero)
  have selected := certificate u z a b c d link69 link71 (q73.symm.trans actual73)
  have sel := selected
  rcases sel with ⟨third,literal70,literal71,literal72,literal73,port70,port72⟩
  have rec70 := actual_cut width rows hc (base+70)
    (phase_lt base 70 hb (by decide)) 2 hw3 _ q70 b bcut
  have rec72 := actual_cut width rows hc (base+72)
    (phase_lt base 72 hb (by decide)) 2 hw3 _ q72 d dcut
  exact ⟨u,z,a,b,c,d,{
    prior := ⟨y,B,C,D,prior⟩
    ucut := prior.carry69_eq
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    actual73 := actual73
    link69 := link69
    link71 := link71
    selected := selected
    literal70 := q70.trans literal70
    literal71 := q71.trans literal71
    literal72 := q72.trans literal72
    cut70_eq_a := rec70.trans port70
    cut72_eq_c := rec72.trans port72 }⟩

theorem caps_phase69_third_formula
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 2 0=
      1+10*highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2+
        4*highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3+
        2*highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3 := by
  obtain ⟨u,z,a,b,c,d,p⟩ := caps_phase69_third_profile width rows hc base hb
  simpa only [p.zval,p.ucut,p.acut,p.ccut] using p.selected.1

theorem caps_phase69_intermediate_cut_relations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 2=
        highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 3 ∧
    highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 2=
        highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 3 := by
  obtain ⟨u,z,a,b,c,d,p⟩ := caps_phase69_third_profile width rows hc base hb
  exact ⟨p.cut70_eq_a.trans p.acut,p.cut72_eq_c.trans p.ccut⟩

theorem caps_phase69_third_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 2 0∈[1,3,5,7,11,13,15,17] := by
  obtain ⟨u,z,a,b,c,d,p⟩ := caps_phase69_third_profile width rows hc base hb
  simpa only [p.zval] using selected_values u a c z.val p.selected.1

theorem caps_phase69_third_ne_eight_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 2 0≠8 ∧
      (rows.getD (base+69) []).getD 2 0≠9 := by
  have h := caps_phase69_third_values width rows hc base hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

#print axioms caps_phase69_third_profile
#print axioms caps_phase69_third_formula
#print axioms caps_phase69_intermediate_cut_relations
#print axioms caps_phase69_third_values
#print axioms caps_phase69_third_ne_eight_nine
end W20ScalarT240.Terminal69Third
