import P196.W20ScalarT240.Terminal57FiveNineReturnAlgebra
import P196.W20ScalarT240.Terminal57FiveHighFifthActual
import P196.W20ScalarT240.Terminal61EightFourthActual

namespace W20ScalarT240.Terminal57FiveNineReturn
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57FiveHighFifth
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

private theorem nine_cuts (w a c v z : Nat)
    (h : Terminal57FiveHigh.Selection w a c v z)
    (source : (w=11 ∧ a=0) ∨ (w=15 ∧ a=1)) : c=0 ∧ v=9 ∧ z=12 := by
  have old := h.2
  have lower := h.1
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at old
  rcases old with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem no_low (r : Nat) (lo : 11≤r) (h : r∈[0,1,2,5,6]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

private theorem high_values (r : Nat) (lo : 11≤r)
    (h : r∈[10,11,14,15,16]) : r∈[11,14,15,16] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

private theorem include_high (r : Nat) (h : r∈[10,11,14,15,16]) :
    r∈[0,1,2,5,6,10,11,14,15,16] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57FiveGlobal.ActualProfile rows base
  later : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 12 r A B C D
  wval : w.val=(rows.getD (base+57) []).getD 3 0
  xval : x.val=(rows.getD (base+57) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5
  q57 : (rows.getD (base+57) []).take 5=[8,9,5,w.val,x.val]
  q58 : (rows.getD (base+58) []).take 5=row58 w.val x a
  q59 : (rows.getD (base+59) []).take 5=row59 w.val x a b
  q60 : (rows.getD (base+60) []).take 5=row60 w.val x a b c
  q61 : (rows.getD (base+61) []).take 4=row61 w.val x a b c d
  scalar : Profile ((row59 w.val x a b).getD 4 0) c.val
    (row59 w.val x a b) (row60 w.val x a b c) (row61 w.val x a b c d)
  selection : SourceSelection w.val x.val a.val b.val c.val
    ((rows.getD (base+61) []).getD 3 0)
  fourth61 : (rows.getD (base+61) []).getD 3 0∈[11,14,15,16]
  cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1
  cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0
  second65 : (rows.getD (base+65) []).getD 1 0=17
  third65 : (rows.getD (base+65) []).getD 2 0∈[11,12,16,17]

theorem caps_phase57_five_nine_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=11 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=15 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    ∃ w x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w x a b c d := by
  have global := Terminal57FiveGlobal.caps_phase57_five_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := global.forward
  have selectedSource : (w.val=11 ∧ A.val=0) ∨ (w.val=15 ∧ A.val=1) := by
    simpa only [p.wval,p.acut] using source
  have zeros := nine_cuts _ _ _ _ _ p.selection selectedSource
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=0 :=
    p.ccut.symm.trans zeros.1
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0 :=
    p.dcut.symm.trans (p.last_zero zeros.2.1)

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
  have q58 : (rows.getD (base+58) []).take 5=row58 w.val x a := by
    change (rows.getD (base+58) []).take 5=
      (step 57 ((rows.getD (base+57) []).take 5) a.val).take 5 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 5 (by decide) hw5 5 (by decide)
  have q59 : (rows.getD (base+59) []).take 5=row59 w.val x a b := by
    change (rows.getD (base+59) []).take 5=
      (step 58 ((rows.getD (base+58) []).take 5) b.val).take 5 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 5 (by decide) hw5 5 (by decide)
  have q60 : (rows.getD (base+60) []).take 5=row60 w.val x a b c := by
    change (rows.getD (base+60) []).take 5=
      (step 59 ((rows.getD (base+59) []).take 5) c.val).take 5 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 5 (by decide) hw5 4 (by decide)
  have q61 : (rows.getD (base+61) []).take 4=row61 w.val x a b c d := by
    change (rows.getD (base+61) []).take 4=
      (step 60 ((rows.getD (base+60) []).take 5) d.val).take 4 at out60
    simpa only [q60,row61] using out60
  have link57 := actual_cut4 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw5 _ q57 a acut
  have first : (x.val+a.val)/10=A.val := link57.symm.trans p.acut.symm
  have newEntry : (w.val=11 ∧ (x.val+a.val)/10=0) ∨
      (w.val=15 ∧ (x.val+a.val)/10=1) := by rw [first]; exact selectedSource
  have link59 := actual_cut4 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw5 _ q59 c ccut
  have link60 := actual_cut4 width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) hw5 _ q60 d dcut
  have result := certificate w.val x a b c d newEntry
    (link59.symm.trans cut59) (link60.symm.trans cut60)
  have value61 : (rows.getD (base+61) []).getD 3 0=
      (row61 w.val x a b c d).getD 3 0 := take_value _ _ 4 3 (by decide) q61
  have lower61 : 11≤(rows.getD (base+61) []).getD 3 0 := by
    rw [value61]
    exact fourth_lower _ _ _ _ _ result.1
  have fixed61 := q61.trans result.1.2.2.2
  have entry61 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) fixed61
  have later := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 12 (Or.inr rfl) entry61
  have laterValues := Terminal61EightFourth.caps_phase61_twelve_fourth_values
    width rows hc base hb entry61
  have high : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
      (rows.getD (base+61) []).getD 3 0∈[10,11,14,15,16] ∧
      (rows.getD (base+65) []).getD 1 0=17 ∧
      (rows.getD (base+65) []).getD 2 0∈[11,12,16,17] := by
    rcases laterValues.2 with low | high
    · exact False.elim (no_low _ lower61 low.2.1)
    · exact high
  have selected := result.2 (by rw [←value61]; exact include_high _ high.2.1)
  exact ⟨w,x,a,b,c,d,{
    prior := global
    later := later
    wval := p.wval
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    scalar := result.1
    selection := by simpa only [value61] using selected
    fourth61 := high_values _ lower61 high.2.1
    cut61 := high.1
    cut63 := laterValues.1
    second65 := high.2.2.1
    third65 := high.2.2.2 }⟩

theorem caps_phase57_five_nine_return_source_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=11 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=15 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    ((rows.getD (base+57) []).getD 3 0,(rows.getD (base+57) []).getD 4 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5)∈
      [(11,0,0),(11,4,1),(15,9,1),(15,10,0),(15,14,0),(15,14,1)] := by
  obtain ⟨w,x,a,b,c,d,p⟩ := caps_phase57_five_nine_return_profile width rows hc base hb hfive source
  simpa only [p.wval,p.xval,p.acut] using source_pairs _ _ _ _ _ _ p.selection

theorem caps_phase57_five_nine_return_later_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=11 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) ∨
      ((rows.getD (base+57) []).getD 3 0=15 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1)) :
    (rows.getD (base+61) []).getD 3 0∈[11,14,15,16] ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 ∧
    (rows.getD (base+65) []).getD 1 0=17 ∧
    (rows.getD (base+65) []).getD 2 0∈[11,12,16,17] := by
  obtain ⟨w,x,a,b,c,d,p⟩ := caps_phase57_five_nine_return_profile width rows hc base hb hfive source
  exact ⟨p.fourth61,p.cut61,p.cut63,p.second65,p.third65⟩

#print axioms caps_phase57_five_nine_return_profile
#print axioms caps_phase57_five_nine_return_source_pairs
#print axioms caps_phase57_five_nine_return_later_values
end W20ScalarT240.Terminal57FiveNineReturn
