import P196.W20ScalarT240.Terminal57FiveEightReturnAlgebra
import P196.W20ScalarT240.Terminal57FiveGlobalActual
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal57FiveEightReturn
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

private theorem eight_cuts (w a c v z : Nat)
    (h : Terminal57FiveHigh.Selection w a c v z)
    (source : (w=10 ∧ a=1) ∨ (w=15 ∧ a=0)) : c=1 ∧ v=8 ∧ z=11 := by
  have old := h.2
  have lower := h.1
  simp only [Terminal57NineOne.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at old
  rcases old with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem earlier_eleven (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (A B C D : Fin 2)
    (p : Terminal57FiveHigh.ActualProfile rows base w A B C D)
    (source : (w.val=10 ∧ A.val=1) ∨ (w.val=15 ∧ A.val=0)) :
    (rows.getD (base+61) []).take 3=[7,8,11] ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=1 := by
  have selected := eight_cuts _ _ _ _ _ p.selection source
  have third61 : (rows.getD (base+61) []).getD 2 0=11 :=
    (take_value _ _ 3 2 (by decide) p.q61).trans selected.2.2
  obtain ⟨oldX,oldA,oldB,oldC,oldD,old⟩ := p.prior
  obtain ⟨y,z,a61,b62,c63,d64,q⟩ := old.later61.earlier61
  have y8 : y.val=8 := q.second61_eq.trans p.second61
  have z11 : z.val=11 := q.third61_eq.trans third61
  exact ⟨by simpa only [y8,z11] using q.prefix61,p.ccut.symm.trans selected.1⟩

private theorem low58_five (l : Nat) (hl : l≤1) :
    (norm [16,18,11,1,9] l).2=0 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

private theorem previous58 (base : Nat) : base+58-1=base+57 := by omega

private theorem cut59_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q58 : (rows.getD (base+58) []).take 5=[16,18,11,1,9])
    (high58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1) :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 := by
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc _ (phase_lt base 58 hb (by decide)))
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have bits : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∨
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
    have bound := ports59.2.2.2.2.1 5
    omega
  rcases bits with hz | ho
  · exact hz
  · have value58 : (rows.getD (base+58) []).getD 4 0=9 :=
      take_value _ _ 5 4 (by decide) q58
    have low58 : lowCarryAt (rows.getD (base+58) [])
        (leftLow (base+58) (cut (base+58))) 5=0 := by
      change (norm ((rows.getD (base+58) []).take 5)
        (leftLow (base+58) (cut (base+58)))).2=0
      rw [q58]
      exact low58_five _ (leftLow_le_one _ _)
    have digit58 : highDigitAt (rows.getD (base+58) []) (scalarCarry (base+58)) 4=0 := by
      have h := highDigitAt_eq (rows.getD (base+58) []) (scalarCarry (base+58)) 4
        (by rw [ports58.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      rw [value58,high58] at h
      exact h
    have mod57 : (base+57+1)%240=base+58 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have mod58 : (base+58+1)%240=base+59 := by
      rcases hb with rfl | rfl | rfl <;> decide
    have edge57 : edgeB width (base+57)
        (rows.getD (base+57) []) (rows.getD (base+58) [])=true := by
      simpa only [mod57] using
        actual_edge width rows hc _ (phase_lt base 57 hb (by decide))
    have edge58 : edgeB width (base+58)
        (rows.getD (base+58) []) (rows.getD (base+59) [])=true := by
      simpa only [mod58] using
        actual_edge width rows hc _ (phase_lt base 58 hb (by decide))
    exact False.elim (ShiftedColumnTrap.shifted_no_trap width (base+58)
      (rows.getD (base+57) []) (rows.getD (base+58) []) (rows.getD (base+59) [])
      (by simpa only [previous58] using edge57) edge58
      (by rw [previous58]; rcases hb with rfl | rfl | rfl <;> decide)
      (by rw [previous58]; rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      5 (by decide) hw low58 high58
      (by simpa only [mod58] using ho) digit58)

private theorem ten_later (a c d r : Nat)
    (h : Terminal61EightFourth.Selection 11 10 a c d r) :
    c=1 ∧ ((a=0 ∧ r=4) ∨ (a=1 ∧ r=6)) := by
  rcases h with ⟨_hz,h⟩ | ⟨bad,_h⟩
  · simp only [Terminal61EightFourth.Eleven] at h
    omega
  · omega

private theorem two_cut_zero (d : Fin 2) : (2+d.val)/10=0 := by
  have hd := d.isLt
  omega

/-- Complete incoming57 and later61/65 profiles stay attached to the same rows.
The four new cut5 inlets are separate from all inherited cut4 inlets. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal57FiveGlobal.ActualProfile rows base
  later : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 11 r A B C D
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
  scalar : Profile w.val x.val a.val b.val c.val
    (row58 w.val x a) (row59 w.val x a b)
    (row60 w.val x a b c) (row61 w.val x a b c d)
  c_zero : c.val=0
  fixed57 : (rows.getD (base+57) []).take 5=[8,9,5,10,14]
  fixed58 : (rows.getD (base+58) []).take 5=[16,18,11,1,9]
  fixed59 : (rows.getD (base+59) []).take 5=[15,16,11,3,11]
  fixed60 : (rows.getD (base+60) []).take 5=[11,14,3,8,2]
  fixed61 : (rows.getD (base+61) []).take 4=[7,8,11,10]
  cut59_four : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=1
  cut60_four : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0
  cut63_three : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0
  cut64_three : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1
  cut63_four : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1
  second65 : (rows.getD (base+65) []).getD 1 0=13
  later_selection :
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 ∧
      (rows.getD (base+65) []).getD 2 0=4) ∨
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 ∧
      (rows.getD (base+65) []).getD 2 0=6)

theorem caps_phase57_five_eight_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (source : ((rows.getD (base+57) []).getD 3 0=10 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) ∨
      ((rows.getD (base+57) []).getD 3 0=15 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0)) :
    ∃ w x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w x a b c d := by
  have global := Terminal57FiveGlobal.caps_phase57_five_profile width rows hc base hb hfive
  obtain ⟨w,A,B,C,D,p⟩ := global.forward
  have selectedSource : (w.val=10 ∧ A.val=1) ∨ (w.val=15 ∧ A.val=0) := by
    simpa only [p.wval,p.acut] using source
  have old := earlier_eleven rows base w A B C D p selectedSource
  have later := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 11 (Or.inl rfl) old.1
  have laterValues := Terminal61EightFourth.caps_phase61_eleven_fourth_values
    width rows hc base hb old.1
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
  have newEntry : (w.val=10 ∧ (x.val+a.val)/10=1) ∨
      (w.val=15 ∧ (x.val+a.val)/10=0) := by rw [first]; exact selectedSource
  have link59 := actual_cut4 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw5 _ q59 c ccut
  have value61 : (rows.getD (base+61) []).getD 3 0=
      (row61 w.val x a b c d).getD 3 0 := take_value _ _ 4 3 (by decide) q61
  have result := certificate w.val x a b c d newEntry (link59.symm.trans old.2)
    (by rw [←value61]; exact laterValues.1)
  obtain ⟨w10,x14,a0,b1,h58,h59,h60,h61⟩ := result
  have fixed58 := q58.trans h58
  have high58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 :=
    bcut.symm.trans b1
  have zero59 := cut59_zero width rows hc base hb hw5 fixed58 high58
  have czero : c.val=0 := ccut.trans zero59
  have fixed60 : (rows.getD (base+60) []).take 5=[11,14,3,8,2] := by
    simpa only [czero,Nat.add_zero] using q60.trans h60
  have fixed61 : (rows.getD (base+61) []).take 4=[7,8,11,10] := by
    simpa only [czero,Nat.add_zero] using q61.trans h61
  obtain ⟨r,A61,B62,C63,D64,laterP⟩ := later
  have rval : r.val=10 := laterP.wval.trans (take_value _ _ 4 3 (by decide) fixed61)
  have selectedLater : Terminal61EightFourth.Selection 11 10 A61.val C63.val D64.val
      ((rows.getD (base+65) []).getD 2 0) := by
    simpa only [rval] using laterP.selection
  have tight := ten_later _ _ _ _ selectedLater
  have link60 := actual_cut4 width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) hw5 _ fixed60 d dcut
  exact ⟨w,x,a,b,c,d,{
    prior := global
    later := ⟨r,A61,B62,C63,D64,laterP⟩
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
    scalar := ⟨w10,x14,a0,b1,h58,h59,h60,h61⟩
    c_zero := czero
    fixed57 := by simpa only [w10,x14] using q57
    fixed58 := fixed58
    fixed59 := q59.trans h59
    fixed60 := fixed60
    fixed61 := fixed61
    cut59_four := old.2
    cut60_four := link60.trans (two_cut_zero d)
    cut63_three := laterValues.2.1
    cut64_three := laterValues.2.2.1
    cut63_four := laterP.ccut.symm.trans tight.1
    second65 := laterValues.2.2.2.1
    later_selection := by simpa only [laterP.acut] using tight.2 }⟩

theorem caps_phase57_five_fifteen_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=15)
    (hcut : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0) :
    False := by
  obtain ⟨w,x,a,b,c,d,p⟩ := caps_phase57_five_eight_return_profile
    width rows hc base hb hfive (Or.inr ⟨hfourth,hcut⟩)
  have wten : (rows.getD (base+57) []).getD 3 0=10 := p.wval.symm.trans p.scalar.1
  exact (by decide : ¬ (15:Nat)=10) (hfourth.symm.trans wten)

theorem caps_phase57_five_ten_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=10)
    (hcut : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) :
    (rows.getD (base+57) []).take 5=[8,9,5,10,14] ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
    (rows.getD (base+61) []).take 4=[7,8,11,10] ∧
    (rows.getD (base+65) []).getD 1 0=13 ∧
    ((highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=0 ∧
        (rows.getD (base+65) []).getD 2 0=4) ∨
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 ∧
        (rows.getD (base+65) []).getD 2 0=6)) := by
  obtain ⟨w,x,a,b,c,d,p⟩ := caps_phase57_five_eight_return_profile
    width rows hc base hb hfive (Or.inl ⟨hfourth,hcut⟩)
  exact ⟨p.fixed57,p.acut.symm.trans p.scalar.2.2.1,
    p.bcut.symm.trans p.scalar.2.2.2.1,p.ccut.symm.trans p.c_zero,
    p.fixed61,p.second65,p.later_selection⟩

theorem caps_phase57_five_ten_high_later
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=10)
    (hcut : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) :
    (rows.getD (base+58) []).take 5=[16,18,11,1,9] ∧
    (rows.getD (base+59) []).take 5=[15,16,11,3,11] ∧
    (rows.getD (base+60) []).take 5=[11,14,3,8,2] ∧
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3=0 ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=1 := by
  obtain ⟨w,x,a,b,c,d,p⟩ := caps_phase57_five_eight_return_profile
    width rows hc base hb hfive (Or.inl ⟨hfourth,hcut⟩)
  exact ⟨p.fixed58,p.fixed59,p.fixed60,p.cut60_four,
    p.cut63_three,p.cut64_three,p.cut63_four⟩

#print axioms caps_phase57_five_eight_return_profile
#print axioms caps_phase57_five_fifteen_zero_excluded
#print axioms caps_phase57_five_ten_high_values
#print axioms caps_phase57_five_ten_high_later
end W20ScalarT240.Terminal57FiveEightReturn
