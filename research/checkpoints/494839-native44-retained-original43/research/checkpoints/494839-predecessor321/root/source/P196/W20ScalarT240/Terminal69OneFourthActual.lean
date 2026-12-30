import P196.W20ScalarT240.Terminal69OneFourthAlgebra
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal69OneFourth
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ u : Fin 2, ∃ z : Fin 19, ∃ A B C D : Fin 2,
    Terminal69Third.ActualProfile rows base u z A B C D
  wval : w.val=(rows.getD (base+69) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 4
  bcut : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 4
  ccut : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 4
  dcut : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 4
  q69 : (rows.getD (base+69) []).take 4=[12,10,1,w.val]
  q70 : (rows.getD (base+70) []).take 4=row70 w a
  q71 : (rows.getD (base+71) []).take 4=row71 w a b
  q72 : (rows.getD (base+72) []).take 4=row72 w a b c
  q73 : (rows.getD (base+73) []).take 3=row73 w a b c d
  selected : Selected w.val ((row73 w a b c d).getD 2 0)

theorem caps_phase69_one_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+69) []).take 3=[12,10,1]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide) (caps_width_five width rows hc)
  obtain ⟨u,z,A,B,C,D,prior⟩ := Terminal69Third.caps_phase69_third_profile width rows hc base hb
  have hz : z.val=1 := prior.zval.trans (take_value _ _ 3 2 (by decide) hentry)
  have formula := prior.selected.1
  have UAC : u.val=0 ∧ A.val=0 ∧ C.val=0 := by omega
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let w0 := (rows.getD (base+69) []).getD 3 0
  have raw69 : (rows.getD (base+69) []).take 4=[12,10,1,w0] := by
    calc
      _ = (rows.getD (base+69) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports69.1]; omega)
      _ = [12,10,1,w0] := by rw [hentry]; rfl
  have wb : w0≤18 := ports69.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw69]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q69 : (rows.getD (base+69) []).take 4=[12,10,1,w.val] := raw69
  obtain ⟨a,acut,out69⟩ := actual_forward width rows hc base hb
    69 (by decide) 4 (by decide) hw4 4 (by decide)
  have q70 : (rows.getD (base+70) []).take 4=row70 w a := by
    change (rows.getD (base+70) []).take 4=
      (step 69 ((rows.getD (base+69) []).take 4) a.val).take 4 at out69
    simpa only [q69,row70] using out69
  obtain ⟨b,bcut,out70⟩ := actual_forward width rows hc base hb
    70 (by decide) 4 (by decide) hw4 4 (by decide)
  have q71 : (rows.getD (base+71) []).take 4=row71 w a b := by
    change (rows.getD (base+71) []).take 4=
      (step 70 ((rows.getD (base+70) []).take 4) b.val).take 4 at out70
    simpa only [q70,row71] using out70
  obtain ⟨c,ccut,out71⟩ := actual_forward width rows hc base hb
    71 (by decide) 4 (by decide) hw4 4 (by decide)
  have q72 : (rows.getD (base+72) []).take 4=row72 w a b c := by
    change (rows.getD (base+72) []).take 4=
      (step 71 ((rows.getD (base+71) []).take 4) c.val).take 4 at out71
    simpa only [q71,row72] using out71
  obtain ⟨d,dcut,out72⟩ := actual_forward width rows hc base hb
    72 (by decide) 4 (by decide) hw4 3 (by decide)
  have q73 : (rows.getD (base+73) []).take 3=row73 w a b c d := by
    change (rows.getD (base+73) []).take 3=
      (step 72 ((rows.getD (base+72) []).take 4) d.val).take 3 at out72
    simpa only [q72,row73] using out72
  have rec69 := actual_cut width rows hc (base+69)
    (phase_lt base 69 hb (by decide)) 3 hw4 _ q69 a acut
  have first : (w.val+a.val)/10=0 :=
    rec69.symm.trans (prior.acut.symm.trans UAC.2.1)
  have rec71 := actual_cut width rows hc (base+71)
    (phase_lt base 71 hb (by decide)) 3 hw4 _ q71 c ccut
  have third : ((row71 w a b).getD 3 0+c.val)/10=0 :=
    rec71.symm.trans (prior.ccut.symm.trans UAC.2.2)
  have cropped : (rows.getD (base+73) []).take 2=(row73 w a b c d).take 2 := by
    have q := congrArg (List.take 2) q73
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using q
  have future : (row73 w a b c d).take 2=[11,12] := cropped.symm.trans prior.actual73
  exact ⟨w,a,b,c,d,{
    prior := ⟨u,z,A,B,C,D,prior⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q69 := q69
    q70 := q70
    q71 := q71
    q72 := q72
    q73 := q73
    selected := certificate w a b c d first third future }⟩

theorem caps_phase69_one_fourth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+69) []).take 3=[12,10,1]) :
    (rows.getD (base+69) []).getD 3 0∈[0,1,2,3,5,6,7] := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase69_one_fourth_profile width rows hc base hb hentry
  have values := source_values _ _ p.selected
  simpa only [p.wval] using values

theorem caps_phase69_one_fourth_seventy_three_relation
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+69) []).take 3=[12,10,1]) :
    Selected ((rows.getD (base+69) []).getD 3 0)
      ((rows.getD (base+73) []).getD 2 0) := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase69_one_fourth_profile width rows hc base hb hentry
  have third := take_value _ _ 3 2 (by decide) p.q73
  simpa only [p.wval,←third] using p.selected

#print axioms caps_phase69_one_fourth_profile
#print axioms caps_phase69_one_fourth_values
#print axioms caps_phase69_one_fourth_seventy_three_relation
end W20ScalarT240.Terminal69OneFourth
