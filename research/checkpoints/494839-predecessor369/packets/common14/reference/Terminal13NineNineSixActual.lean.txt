import P196.W20ScalarT240.Terminal13NineNineSixAlgebra
import P196.W20ScalarT240.Terminal13NineNineReturnActual
import P196.W20ScalarT240.Terminal29SevenHigh33Actual
import P196.W20ScalarT240.Terminal33NineEightFourteenActual
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal13NineNineSix
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤34) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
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

private theorem actual_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t i : Nat) (ht : t<240) (hi : i<width) (value next old : Nat)
    (hv : (rows.getD t []).getD i 0=value)
    (hn : highCarryAt (rows.getD t []) (scalarCarry t) (i+1)=next)
    (ho : highCarryAt (rows.getD t []) (scalarCarry t) i=old) :
    (value+next)/10=old := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have rec := highCarryAt_eq (rows.getD t []) (scalarCarry t) i
    (by rw [ports.1]; exact hi)
  rw [hv,hn,ho] at rec
  exact rec.symm


private theorem caps_extend (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240)
    (n : Nat) (hn : n<width) (p : List Nat)
    (entry : (rows.getD t []).take n=p) :
    ∃ x : Fin 19, x.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [x.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have extended : (rows.getD t []).take (n+1)=p ++ [(rows.getD t []).getD n 0] := by
    rw [take_succ_getD _ n (by rw [ports.1]; exact hn),entry]
  have bound : (rows.getD t []).getD n 0≤18 := ports.2.2.1 _
    (List.mem_of_mem_take (by rw [extended]; simp))
  let x : Fin 19 := ⟨(rows.getD t []).getD n 0,Nat.lt_succ_of_le bound⟩
  exact ⟨x,rfl,extended⟩

structure ReturnActualProfile (rows : List (List Nat)) (base : Nat)
    (t : Fin 4) (g h : Fin 2) : Prop where
  tval : 6+t.val=(rows.getD (base+31) []).getD 7 0
  gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8
  hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8
  q31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,6+t.val]
  q32 : (rows.getD (base+32) []).take 8=return32 t g
  q33 : (rows.getD (base+33) []).take 7=return33 t g h
  eighth31 : (rows.getD (base+31) []).getD 7 0=7
  inlet31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1
  row32 : (rows.getD (base+32) []).take 8=[18,1,0,11,18,0,17,15]
  row33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,14]

theorem caps_phase31_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (entry31 : (rows.getD (base+31) []).take 7=[8,10,9,15,8,10,8])
    (lower31 : 6≤(rows.getD (base+31) []).getD 7 0)
    (upper31 : (rows.getD (base+31) []).getD 7 0≤9)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 7=0)
    (value33 : (rows.getD (base+33) []).getD 6 0=14) :
    ∃ t : Fin 4, ∃ g h : Fin 2, ReturnActualProfile rows base t g h := by
  let t : Fin 4 := ⟨(rows.getD (base+31) []).getD 7 0-6,by omega⟩
  have tval : 6+t.val=(rows.getD (base+31) []).getD 7 0 := by
    change 6+((rows.getD (base+31) []).getD 7 0-6)=(rows.getD (base+31) []).getD 7 0
    omega
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  have q31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,6+t.val] := by
    rw [take_succ_getD _ 7 (by rw [ports31.1]; omega),entry31,←tval] <;> rfl
  obtain ⟨g,gg,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 8 (by decide) hw8 8 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8 := gg
  have q32 : (rows.getD (base+32) []).take 8=return32 t g := by
    change (rows.getD (base+32) []).take 8=
      (step 31 ((rows.getD (base+31) []).take 8) g.val).take 8 at out31
    change (rows.getD (base+32) []).take 8=
      (step 31 [8,10,9,15,8,10,8,6+t.val] g.val).take 8
    simpa only [q31] using out31
  obtain ⟨h,hh,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 8 (by decide) hw8 7 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 8 := hh
  have q33 : (rows.getD (base+33) []).take 7=return33 t g h := by
    change (rows.getD (base+33) []).take 7=
      (step 32 ((rows.getD (base+32) []).take 8) h.val).take 7 at out32
    change (rows.getD (base+33) []).take 7=(step 32 (return32 t g) h.val).take 7
    simpa only [q32] using out32
  have gate31 := actual_gate width rows hc (base+31) 7
    (phase_lt base 31 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
    (6+t.val) g.val 0 tval.symm gcut.symm cut31
  have actual33 := take_value _ _ 7 6 (by decide) q33
  have selected := return_certificate t g h gate31 (actual33.symm.trans value33)
  have eighth31 : (rows.getD (base+31) []).getD 7 0=7 := by
    simpa only [selected.1] using tval.symm
  exact ⟨t,g,h,{
    tval := tval
    gcut := gcut
    hcut := hcut
    q31 := q31
    q32 := q32
    q33 := q33
    eighth31 := eighth31
    inlet31 := gcut.symm.trans selected.2.1
    row32 := q32.trans selected.2.2.1
    row33 := q33.trans selected.2.2.2 }⟩

theorem caps_phase31_ninth_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,7])
    (upper31 : (rows.getD (base+31) []).getD 8 0≤10)
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1)
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1) :
    False := by
  let v : Fin 11 := ⟨(rows.getD (base+31) []).getD 8 0,Nat.lt_succ_of_le upper31⟩
  have vval : v.val=(rows.getD (base+31) []).getD 8 0 := rfl
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  have q31 : (rows.getD (base+31) []).take 9=[8,10,9,15,8,10,8,7,v.val] := by
    rw [take_succ_getD _ 8 (by rw [ports31.1]; omega),entry31,←vval] <;> rfl
  obtain ⟨b,bb,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 9 (by decide) hw9 9 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 9 := bb
  have q32 : (rows.getD (base+32) []).take 9=small32 v b := by
    change (rows.getD (base+32) []).take 9=
      (step 31 ((rows.getD (base+31) []).take 9) b.val).take 9 at out31
    change (rows.getD (base+32) []).take 9=
      (step 31 [8,10,9,15,8,10,8,7,v.val] b.val).take 9
    simpa only [q31] using out31
  obtain ⟨c,cc,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 9 (by decide) hw9 8 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 9 := cc
  have q33 : (rows.getD (base+33) []).take 8=small33 v b c := by
    change (rows.getD (base+33) []).take 8=
      (step 32 ((rows.getD (base+32) []).take 9) c.val).take 8 at out32
    change (rows.getD (base+33) []).take 8=(step 32 (small32 v b) c.val).take 8
    simpa only [q32] using out32
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let d : Fin 2 := ⟨highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 8,
    Nat.lt_succ_of_le (ports33.2.2.2.2.1 8)⟩
  have dcut : d.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 8 := rfl
  have gate31 := actual_gate width rows hc (base+31) 8
    (phase_lt base 31 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 8<9) hw9)
    v.val b.val 1 vval.symm bcut.symm cut31
  have gate33 := actual_gate width rows hc (base+33) 7
    (phase_lt base 33 hb (by decide)) (Nat.lt_of_lt_of_le (by decide : 7<9) hw9)
    ((small33 v b c).getD 7 0) d.val 1
    (take_value _ _ 8 7 (by decide) q33) dcut.symm cut33
  exact small_excluded v b c d gate31 gate33

theorem caps_phase30_eighth_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw9 : 9≤width)
    (entry30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,0])
    (cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1)
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1) :
    False := by
  obtain ⟨x,xval,extended⟩ := caps_extend width rows hc (base+30)
    (phase_lt base 30 hb (by decide)) 8
    (Nat.lt_of_lt_of_le (by decide : 8<9) hw9) _ entry30
  have q30 : (rows.getD (base+30) []).take 9=[15,4,5,9,18,10,16,0,x.val] :=
    extended
  obtain ⟨a,aa,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 9 (by decide) hw9 9 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 9 := aa
  have q31 : (rows.getD (base+31) []).take 9=zero31 x a := by
    change (rows.getD (base+31) []).take 9=
      (step 30 ((rows.getD (base+30) []).take 9) a.val).take 9 at out30
    change (rows.getD (base+31) []).take 9=
      (step 30 [15,4,5,9,18,10,16,0,x.val] a.val).take 9
    simpa only [q30] using out30
  have selected := zero_first x a
  have cropped : (rows.getD (base+31) []).take 8=(zero31 x a).take 8 := by
    have h := congrArg (List.take 8) q31
    simpa only [List.take_take] using h
  have entry31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,7] :=
    cropped.trans selected.1
  have value31 := take_value _ _ 9 8 (by decide) q31
  have upper31 : (rows.getD (base+31) []).getD 8 0≤10 := by
    rw [value31]
    exact selected.2
  exact caps_phase31_ninth_small_excluded
    width rows hc base hb hw9 entry31 upper31 cut31 cut33

structure OriginalProfile (rows : List (List Nat)) (base : Nat) (k11 : Fin 2) : Prop where
  prior : Terminal13NineNineReturn.OriginalProfile rows base k11
  prior33 : Terminal29SevenHigh33.OriginalProfile rows base k11
  fourteen : (rows.getD (base+33) []).getD 6 0=14 ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 7=1
  returning : ∃ t : Fin 4, ∃ g h : Fin 2, ReturnActualProfile rows base t g h
  cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=1
  cut27 : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=0
  cut29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1
  cut30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1
  cut31 : highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1
  q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,6]
  q27 : (rows.getD (base+27) []).take 9=[14,13,6,4,5,8,8,9,12]
  q28 : (rows.getD (base+28) []).take 9=[9,7,13,8,10,16,17,9,4]
  q29 : (rows.getD (base+29) []).take 8=[17,11,12,9,8,15,7,14]
  q30 : (rows.getD (base+30) []).take 8=[15,4,5,9,18,10,16,9]
  q31 : (rows.getD (base+31) []).take 8=[8,10,9,15,8,10,8,7]
  q32 : (rows.getD (base+32) []).take 8=[18,1,0,11,18,0,17,15]
  q33 : (rows.getD (base+33) []).take 7=[10,1,2,11,9,8,14]

theorem caps_original_nine_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧ OriginalProfile rows base k11 := by
  obtain ⟨hw,prior⟩ := Terminal13NineNineReturn.caps_original_nine_return_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have prior33 := (Terminal29SevenHigh33.caps_original_high33_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth).2
  have fourteen := Terminal33NineEightFourteen.caps_original_high33_seventh_fourteen
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  obtain ⟨x,A,B,C,D,E,extension⟩ := prior33.extension
  have old := prior33.prior.prior
  obtain ⟨t,G,H,returning⟩ := caps_phase31_fourteen_profile
    width rows hc base hb (Nat.le_trans (by decide : 8≤12) hw)
    old.q31 extension.lower31 extension.upper31 old.cut31 fourteen.1
  obtain ⟨i,a,b,c,d,e,f,g,icut,late⟩ := prior.late
  have take31 : (rows.getD (base+31) []).getD 7 0=
      ((rows.getD (base+31) []).take 8).getD 7 0 :=
    take_value _ _ 8 7 (by decide) rfl
  have value31 : ((rows.getD (base+31) []).take 8).getD 7 0=7 :=
    take31.symm.trans returning.eighth31
  have inlet31 : g.val=1 := late.gcut.trans returning.inlet31
  have selected := coalesced_profile i.val a.val c.val d.val e.val f.val g.val
    ((rows.getD (base+27) []).take 9) ((rows.getD (base+28) []).take 9)
    ((rows.getD (base+29) []).take 8) ((rows.getD (base+30) []).take 8)
    ((rows.getD (base+31) []).take 8) late.selected late.inlet25 value31 inlet31
  rcases selected with low | high
  · obtain ⟨hi,ha,hc0,he,hg,hr⟩ := low
    exact False.elim (caps_phase30_eighth_zero_excluded
      width rows hc base hb (Nat.le_trans (by decide : 9≤12) hw)
      hr.2.2.2.1 returning.inlet31 fourteen.2)
  · obtain ⟨hi,ha,hc0,he,hf,hg,hr⟩ := high
    have q25 : (rows.getD (base+25) []).take 9=[8,12,10,1,1,7,15,13,6] := by
      simpa only [hi] using late.q25
    exact ⟨hw,{
      prior := prior
      prior33 := prior33
      fourteen := fourteen
      returning := ⟨t,G,H,returning⟩
      cut23 := icut.symm.trans hi
      cut27 := late.ccut.symm.trans hc0
      cut29 := late.ecut.symm.trans he
      cut30 := late.fcut.symm.trans hf
      cut31 := late.gcut.symm.trans hg
      q25 := q25
      q27 := hr.1
      q28 := hr.2.1
      q29 := hr.2.2.1
      q30 := hr.2.2.2.1
      q31 := hr.2.2.2.2
      q32 := returning.row32
      q33 := returning.row33 }⟩

theorem caps_original_nine_six_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (nine : (rows.getD (base+17) []).getD 9 0=9) :
    12≤width ∧
    (rows.getD (base+25) []).getD 8 0=6 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 10=1 ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 9=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 8=1 ∧
    highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 8=1 ∧
    highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 8=1 := by
  obtain ⟨hw,p⟩ := caps_original_nine_six_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth nine
  have ninth25 : (rows.getD (base+25) []).getD 8 0=6 :=
    take_value _ _ 9 8 (by decide) p.q25
  exact ⟨hw,ninth25,p.cut23,p.cut27,p.cut29,p.cut30,p.cut31⟩

#print axioms caps_phase31_fourteen_profile
#print axioms caps_phase31_ninth_small_excluded
#print axioms caps_phase30_eighth_zero_excluded
#print axioms caps_original_nine_six_profile
#print axioms caps_original_nine_six_ports
end W20ScalarT240.Terminal13NineNineSix
