import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra
import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual

namespace W20ScalarT240.Terminal57FiveHighMiddle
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+e.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←he]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w x v : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57FiveReturnGlobal.ActualProfile rows base
  wval : w.val=(rows.getD (base+57) []).getD 3 0
  xval : x.val=(rows.getD (base+57) []).getD 4 0
  vval : v.val=(rows.getD (base+59) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  q57 : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x.val]
  q58 : (rows.getD (base+58) []).take 5=Terminal57FiveHighFifth.row58 w.val x a
  q59raw : (rows.getD (base+59) []).take 5=Terminal57FiveHighFifth.row59 w.val x a b
  q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,v.val]
  q60 : (rows.getD (base+60) []).take 5=row60 v c
  q61 : (rows.getD (base+61) []).take 4=row61 v c d
  source : SourceProfile w.val (Terminal57FiveHighFifth.row59 w.val x a b)
  lower13 : w.val=13 → 7≤v.val
  selection : Selection v.val c.val ((rows.getD (base+61) []).getD 2 0)
    ((rows.getD (base+61) []).getD 3 0)


private structure SourceState (rows : List (List Nat)) (base : Nat)
    (w x v : Fin 19) (a b : Fin 2) : Prop where
  prior : Terminal57FiveReturnGlobal.ActualProfile rows base
  wval : w.val=(rows.getD (base+57) []).getD 3 0
  xval : x.val=(rows.getD (base+57) []).getD 4 0
  vval : v.val=(rows.getD (base+59) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  q57 : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x.val]
  q58 : (rows.getD (base+58) []).take 5=Terminal57FiveHighFifth.row58 w.val x a
  q59raw : (rows.getD (base+59) []).take 5=Terminal57FiveHighFifth.row59 w.val x a b
  q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,v.val]
  source : SourceProfile w.val (Terminal57FiveHighFifth.row59 w.val x a b)
  lower13 : w.val=13 → 7≤v.val
  lower : 5≤v.val
  upper : v.val≤16

private theorem source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=17 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    ∃ w x v : Fin 19, ∃ a b : Fin 2, SourceState rows base w x v a b := by
  have prior := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := prior.prior.forward
  have chosen : (w.val=13 ∧ A.val=0) ∨ (w.val=17 ∧ A.val=1) := by
    simpa only [p.wval,p.acut] using source
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 4 0
  have q57raw : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 4 ++ [x0] :=
        take_succ_getD _ 4 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [8,9,5,w.val,x0] := congrArg (fun q : List Nat => q ++ [x0]) p.q57
  have xb : x0≤18 := ports.2.2.1 x0
    (List.mem_of_mem_take (by rw [q57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q57 : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x.val] := q57raw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 5 (by decide) hw5 5 (by decide)
  have q58 : (rows.getD (base+58) []).take 5=Terminal57FiveHighFifth.row58 w.val x a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    simpa only [q57,Terminal57FiveHighFifth.row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59raw : (rows.getD (base+59) []).take 5=Terminal57FiveHighFifth.row59 w.val x a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    simpa only [q58,Terminal57FiveHighFifth.row59] using out58
  have link57 := actual_cut4 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw5 _ q57 a acut
  have first : (x.val+a.val)/10=A.val := link57.symm.trans p.acut.symm
  have initial : (w.val=13 ∧ (x.val+a.val)/10=0) ∨
      (w.val=17 ∧ (x.val+a.val)/10=1) := by rw [first]; exact chosen
  have sourceProfile := source_certificate w.val x a b initial
  let v0 := (rows.getD (base+59) []).getD 4 0
  have value59 : v0=(Terminal57FiveHighFifth.row59 w.val x a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q59raw
  have lower0 : 5≤v0 := by rw [value59]; exact sourceProfile.2.1
  have upper0 : v0≤16 := by rw [value59]; exact sourceProfile.2.2.1
  let v : Fin 19 := ⟨v0,Nat.lt_of_le_of_lt upper0 (by decide)⟩
  have lower : 5≤v.val := lower0
  have upper : v.val≤16 := upper0
  have lower13 : w.val=13 → 7≤v.val := by
    intro hw
    change 7≤v0
    rw [value59]
    exact sourceProfile.2.2.2 hw
  have four59 : (rows.getD (base+59) []).take 4=[15,16,11,8] := by
    have cropped : (rows.getD (base+59) []).take 4=
        (Terminal57FiveHighFifth.row59 w.val x a b).take 4 := by
      simpa only [List.take_take] using congrArg (List.take 4) q59raw
    exact cropped.trans sourceProfile.1
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,v.val] := by
    calc
      _ = (rows.getD (base+59) []).take 4 ++ [v.val] :=
        take_succ_getD _ 4 (by rw [ports59.1]; exact Nat.lt_of_lt_of_le (by decide) hw5)
      _ = [15,16,11,8,v.val] := congrArg (fun q : List Nat => q ++ [v.val]) four59
  exact ⟨w,x,v,a,b,{
    prior := prior
    wval := p.wval
    xval := rfl
    vval := rfl
    acut := acut
    bcut := bcut
    q57 := q57
    q58 := q58
    q59raw := q59raw
    q59 := q59
    source := sourceProfile
    lower13 := lower13
    lower := lower
    upper := upper }⟩

private structure FutureState (rows : List (List Nat)) (base : Nat)
    (v : Fin 19) (c d : Fin 2) : Prop where
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  q60 : (rows.getD (base+60) []).take 5=row60 v c
  q61 : (rows.getD (base+61) []).take 4=row61 v c d

private theorem future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (v : Fin 19) (q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,v.val]) :
    ∃ c d : Fin 2, FutureState rows base v c d := by
  have hw5 : 5≤width := caps_width_five width rows hc
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 v c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 v c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    simpa only [q60,row61] using out60
  exact ⟨c,d,{
    ccut := ccut
    dcut := dcut
    q60 := q60
    q61 := q61 }⟩

theorem caps_phase57_five_high_middle_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=17 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    ∃ w x v : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w x v a b c d := by
  obtain ⟨w,x,v,a,b,p⟩ := source_profile width rows hc base hb hfive source
  obtain ⟨c,d,q⟩ := future_profile width rows hc base hb v p.q59
  have targetActual : Target ((rows.getD (base+61) []).getD 2 0)
      ((rows.getD (base+61) []).getD 3 0) := by
    rcases p.prior.returns with ⟨hz,hr,_second,_third⟩ | ⟨hz,hr,_second,_third⟩
    · exact Or.inl ⟨hz,hr⟩
    · exact Or.inr ⟨hz,hr⟩
  have zlink : (rows.getD (base+61) []).getD 2 0=(row61 v c d).getD 2 0 :=
    take_value _ _ 4 2 (by decide) q.q61
  have rlink : (rows.getD (base+61) []).getD 3 0=(row61 v c d).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q.q61
  have target : Target ((row61 v c d).getD 2 0) ((row61 v c d).getD 3 0) := by
    rw [←zlink,←rlink]
    exact targetActual
  have selected := certificate v c d p.lower p.upper target
  exact ⟨w,x,v,a,b,c,d,{
    prior := p.prior
    wval := p.wval
    xval := p.xval
    vval := p.vval
    acut := p.acut
    bcut := p.bcut
    ccut := q.ccut
    dcut := q.dcut
    q57 := p.q57
    q58 := p.q58
    q59raw := p.q59raw
    q59 := p.q59
    q60 := q.q60
    q61 := q.q61
    source := p.source
    lower13 := p.lower13
    selection := by rw [zlink,rlink]; exact selected }⟩

theorem caps_phase57_five_high_middle_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=13 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=17 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    (rows.getD (base+59) []).getD 4 0∈[5,6,7,8,10,11,12,13,15] := by
  obtain ⟨w,x,v,a,b,c,d,p⟩ :=
    caps_phase57_five_high_middle_profile width rows hc base hb hfive source
  have values := (selected_values _ _ _ _ p.selection).1
  simpa only [p.vval] using values

theorem caps_phase57_five_thirteen_eleven_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13)
    (hthird : (rows.getD (base+61) []).getD 2 0=11) :
    ((rows.getD (base+59) []).getD 4 0=7 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
      (rows.getD (base+61) []).getD 3 0=14) ∨
    ((rows.getD (base+59) []).getD 4 0=8 ∧
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
      (rows.getD (base+61) []).getD 3 0=15) := by
  have cut := (Terminal57FiveHighFifth.caps_phase57_five_remaining_values
    width rows hc base hb hfive).2 hfourth
  obtain ⟨w,x,v,a,b,c,d,p⟩ := caps_phase57_five_high_middle_profile
    width rows hc base hb hfive (Or.inl ⟨hfourth,cut⟩)
  have selected := p.selection
  rw [hthird] at selected
  have result := source13_eleven _ _ _ selected (p.lower13 (p.wval.trans hfourth))
  simpa only [p.vval,p.ccut] using result

#print axioms caps_phase57_five_high_middle_profile
#print axioms caps_phase57_five_high_middle_values
#print axioms caps_phase57_five_thirteen_eleven_pairs
end W20ScalarT240.Terminal57FiveHighMiddle
