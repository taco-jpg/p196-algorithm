import Lean
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFutureAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixteenElevenActual
import P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
import P196.W20ScalarT240.ShiftedColumnDeadEnds
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SeventeenElevenFutureLowLate" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal57FiveFifteenFourteenNextActual
    `W20ScalarT240.Terminal57FiveFifteenFourteenNext.low_late_profile)
private abbrev low_late_profile := p196SeventeenElevenFutureLowLate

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

private theorem shifted58_context
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    edgeB width ((base+58)-1) (rows.getD (base+57) []) (rows.getD (base+58) [])=true ∧
    edgeB width (base+58) (rows.getD (base+58) []) (rows.getD (base+59) [])=true ∧
    clock ((base+58)-1)=0 ∧ advance ((base+58)-1)≠1 ∧
    clock (base+58)=1 ∧ advance (base+58)≠1 ∧
    (base+58+1)%240=base+59 := by
  have first := actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide))
  have second := actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have pred : (base+58)-1=base+57 := by omega
  have next57 : (base+57+1)%240=base+58 := by omega
  have next58 : (base+58+1)%240=base+59 := by omega
  rw [next57] at first
  rw [next58] at second
  have clocks : clock ((base+58)-1)=0 ∧ advance ((base+58)-1)≠1 ∧
      clock (base+58)=1 ∧ advance (base+58)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  exact ⟨by simpa only [pred] using first,second,clocks.1,clocks.2.1,
    clocks.2.2.1,clocks.2.2.2,next58⟩


structure EarlyProfile (rows : List (List Nat)) (base : Nat)
    (B C D : Fin 2) : Prop where
  q57 : (rows.getD (base+57) []).take 7=[8,9,5,17,16,11,9]
  cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0
  Bcut : B.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7
  Dcut : D.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  q58 : (rows.getD (base+58) []).take 7=[16,18,11,15,14,3,9]
  q59 : (rows.getD (base+59) []).take 7=[15,16,11,8,11,8,12+B.val]
  q60 : (rows.getD (base+60) []).take 7=[11,14,3,18,2,18,4+2*B.val+C.val]
  q61 : (rows.getD (base+61) []).take 6=[7,8,12,11,11,14+B.val]
  sum_one : B.val+C.val=1
  cut58_six : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=B.val
  cut59_six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0

theorem caps_phase57_seventeen_sixteen_eleven_nine_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry57 : (rows.getD (base+57) []).take 7=[8,9,5,17,16,11,9])
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) :
    7≤width ∧ ∃ B C D : Fin 2, EarlyProfile rows base B C D := by
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  have ports58 := edge_ports width (base+58) _ _
    (actual_edge width rows hc (base+58) (phase_lt base 58 hb (by decide)))
  have hw : 7≤width := by
    have lengths := congrArg List.length entry57
    simp only [List.length_take,List.length_cons,List.length_nil] at lengths
    rw [ports57.1] at lengths
    omega
  obtain ⟨A,Acut,edge57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw 7 (by decide)
  have Azero : A.val=0 := Acut.trans cut57
  have q58 : (rows.getD (base+58) []).take 7=early58 := by
    simpa only [entry57,Azero,forwardPrefix,early58] using edge57
  obtain ⟨B,Bcut,edge58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  have q59 : (rows.getD (base+59) []).take 7=early59 B := by
    simpa only [q58,forwardPrefix,early59] using edge58
  obtain ⟨C,Ccut,edge59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw 7 (by decide)
  have q60 : (rows.getD (base+60) []).take 7=early60 B C := by
    simpa only [q59,forwardPrefix,early60] using edge59
  obtain ⟨D,Dcut,edge60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw 6 (by decide)
  have q61 : (rows.getD (base+61) []).take 6=early61 B C D := by
    simpa only [q60,forwardPrefix,early61] using edge60
  have literal := early_rows B C D
  have row58 : (rows.getD (base+58) []).take 7=[16,18,11,15,14,3,9] :=
    q58.trans literal.1
  have row59 : (rows.getD (base+59) []).take 7=[15,16,11,8,11,8,12+B.val] :=
    q59.trans literal.2.1
  have row60 : (rows.getD (base+60) []).take 7=[11,14,3,18,2,18,4+2*B.val+C.val] :=
    q60.trans literal.2.2.1
  have lo57 : lowCarryAt (rows.getD (base+57) [])
      (leftLow (base+57) (cut (base+57))) 7=1 := by
    simpa only [lowCarryAt,entry57] using
      low57 (leftLow (base+57) (cut (base+57))) (leftLow_le_one _ _)
  have lo58 : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 7=0 := by
    simpa only [lowCarryAt,row58] using
      low58 (leftLow (base+58) (cut (base+58))) (leftLow_le_one _ _)
  have value58 : (rows.getD (base+58) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) row58
  obtain ⟨edgeA,edgeB,clockA,advanceA,clockB,advanceB,next58⟩ :=
    shifted58_context width rows hc base hb
  have pred58 : (base+58)-1=base+57 := by omega
  have bCases : B.val=0 ∨ B.val=1 := by have h := B.isLt; omega
  have cCases : C.val=0 ∨ C.val=1 := by have h := C.isLt; omega
  have sum : B.val+C.val=1 := by
    rcases bCases with bZero | bOne <;> rcases cCases with cZero | cOne
    · have previous : highDigitAt (rows.getD (base+58) [])
          (scalarCarry (base+58)) (7-1)=9 := by
        have h := highDigitAt_eq (rows.getD (base+58) [])
          (scalarCarry (base+58)) 6 (by rw [ports58.1]; omega)
        rw [value58,←Bcut,bZero] at h
        exact h
      have targetZero : highCarryAt (rows.getD (base+59) [])
          (scalarCarry ((base+58+1)%240)) 7=0 := by
        rw [next58]
        exact Ccut.symm.trans cZero
      exact False.elim (ShiftedColumnDeadEnds.shifted_no_low_dead_end
        width (base+58) (rows.getD (base+57) []) (rows.getD (base+58) [])
        (rows.getD (base+59) []) edgeA edgeB clockA advanceA clockB advanceB
        7 (by decide) hw
        (by simpa only [pred58] using lo57)
        (by simpa only [pred58] using cut57)
        lo58 (Bcut.symm.trans bZero) targetZero previous)
    · omega
    · omega
    · have previous : highDigitAt (rows.getD (base+58) [])
          (scalarCarry (base+58)) (7-1)=0 := by
        have h := highDigitAt_eq (rows.getD (base+58) [])
          (scalarCarry (base+58)) 6 (by rw [ports58.1]; omega)
        rw [value58,←Bcut,bOne] at h
        exact h
      have targetOne : highCarryAt (rows.getD (base+59) [])
          (scalarCarry ((base+58+1)%240)) 7=1 := by
        rw [next58]
        exact Ccut.symm.trans cOne
      exact False.elim (ShiftedColumnTrap.shifted_no_trap
        width (base+58) (rows.getD (base+57) []) (rows.getD (base+58) [])
        (rows.getD (base+59) []) edgeA edgeB clockA advanceA clockB advanceB
        7 (by decide) hw lo58 (Bcut.symm.trans bOne) targetOne previous)
  have old58 : highCarryAt (rows.getD (base+58) [])
      (scalarCarry (base+58)) 6=B.val := by
    have same := actual_cut width rows hc (base+58)
      (phase_lt base 58 hb (by decide)) 6 hw _ row58 B Bcut
    change highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6=
      (9+B.val)/10 at same
    have quotient : (9+B.val)/10=B.val := by have h := B.isLt; omega
    exact same.trans quotient
  have old59 : highCarryAt (rows.getD (base+59) [])
      (scalarCarry (base+59)) 6=1 := by
    have same := actual_cut width rows hc (base+59)
      (phase_lt base 59 hb (by decide)) 6 hw _ row59 C Ccut
    exact same.trans literal.2.2.2.2.1
  have old60 : highCarryAt (rows.getD (base+60) [])
      (scalarCarry (base+60)) 6=0 := by
    have same := actual_cut width rows hc (base+60)
      (phase_lt base 60 hb (by decide)) 6 hw _ row60 D Dcut
    exact same.trans literal.2.2.2.2.2
  exact ⟨hw,B,C,D,{
    q57 := entry57
    cut57 := cut57
    Bcut := Bcut
    Ccut := Ccut
    Dcut := Dcut
    q58 := row58
    q59 := row59
    q60 := row60
    q61 := q61.trans (early_correlated B C D sum)
    sum_one := sum
    cut58_six := old58
    cut59_six := old59
    cut60_six := old60 }⟩


structure LateProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i a b c d : Fin 2) : Prop where
  width_six : 6≤width
  previous : ∃ A B C D : Fin 2,
    Terminal57FiveFifteenFourteenNext.LowLateProfile rows base A B C D
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  q61 : (rows.getD (base+61) []).take 6=[7,8,12,11,11,14+i.val]
  q62 : (rows.getD (base+62) []).take 6=late62 i a
  q63 : (rows.getD (base+63) []).take 6=late63 i a b
  q64 : (rows.getD (base+64) []).take 6=late64 i a b c
  q65 : (rows.getD (base+65) []).take 5=late65 i a b c d
  selected : LateSelected i.val a.val c.val ((rows.getD (base+65) []).getD 4 0)
  cut61_five_one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1
  cut62_five_one : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1
  cut63_five_zero : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0
  cut64_five_one : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=1
  fifth65_bounds : 9≤(rows.getD (base+65) []).getD 4 0 ∧
    (rows.getD (base+65) []).getD 4 0≤14

theorem caps_phase61_eight_twelve_eleven_fourteen_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Fin 2)
    (entry61 : (rows.getD (base+61) []).take 6=[7,8,12,11,11,14+i.val]) :
    ∃ a b c d : Fin 2, LateProfile width rows base i a b c d := by
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))
  have hw : 6≤width := by
    have lengths := congrArg List.length entry61
    simp only [List.length_take,List.length_cons,List.length_nil] at lengths
    rw [ports61.1] at lengths
    omega
  have entry5 : (rows.getD (base+61) []).take 5=[7,8,12,11,11] := by
    have cropped := congrArg (List.take 5) entry61
    simpa only [List.take_take] using cropped
  obtain ⟨A,B,C,D,prior⟩ := low_late_profile width rows hc base hb (by omega) entry5
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1 :=
    prior.acut.symm.trans prior.selected.1
  have cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 :=
    prior.ccut.symm.trans prior.selected.2.1
  obtain ⟨a,acut,edge61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=late62 i a := by
    simpa only [entry61,forwardPrefix,late62] using edge61
  obtain ⟨b,bcut,edge62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=late63 i a b := by
    simpa only [q62,forwardPrefix,late63] using edge62
  obtain ⟨c,ccut,edge63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw 6 (by decide)
  have q64 : (rows.getD (base+64) []).take 6=late64 i a b c := by
    simpa only [q63,forwardPrefix,late64] using edge63
  obtain ⟨d,dcut,edge64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw 5 (by decide)
  have q65 : (rows.getD (base+65) []).take 5=late65 i a b c d := by
    simpa only [q64,forwardPrefix,late65] using edge64
  have middle : ((late63 i a b).getD 5 0+c.val)/10=0 := by
    have same := actual_cut width rows hc (base+63)
      (phase_lt base 63 hb (by decide)) 5 hw _ q63 c ccut
    rw [cut63] at same
    exact same.symm
  have result := late_certificate i a b c d middle
  have value65 : (rows.getD (base+65) []).getD 4 0=
      (late65 i a b c d).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q65
  have selected : LateSelected i.val a.val c.val
      ((rows.getD (base+65) []).getD 4 0) := by
    rw [value65]
    exact result.1
  have cut62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1 := by
    have same := actual_cut width rows hc (base+62)
      (phase_lt base 62 hb (by decide)) 5 hw _ q62 b bcut
    exact same.trans result.2.2.2.2.2.1
  have cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=1 := by
    have same := actual_cut width rows hc (base+64)
      (phase_lt base 64 hb (by decide)) 5 hw _ q64 d dcut
    exact same.trans result.2.2.2.2.2.2
  have bounds := fifth65_bounds i.val a.val c.val _
    (by have h := c.isLt; omega) selected
  exact ⟨a,b,c,d,{
    width_six := hw
    previous := ⟨A,B,C,D,prior⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := entry61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    selected := selected
    cut61_five_one := cut61
    cut62_five_one := cut62
    cut63_five_zero := cut63
    cut64_five_one := cut64
    fifth65_bounds := ⟨bounds.1,bounds.2.1⟩ }⟩


structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 E F G B58 C59 D60 a61 b62 c63 d64 : Fin 2) :
    Prop where
  prior : Terminal57FiveSeventeenSixteenEleven.ActualProfile
    width rows base m y v z u r s k
      A B a b e alpha beta gamma b58 c59 d60 E F G
  early : EarlyProfile rows base B58 C59 D60
  late : LateProfile width rows base B58 a61 b62 c63 d64
  old58 : b58.val=B58.val
  old59_one : c59.val=1
  old60_zero : d60.val=0

theorem profile_eleven_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma b58 c59 d60 E F G : Fin 2)
    (old : Terminal57FiveSeventeenSixteenEleven.ActualProfile
      width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 E F G) :
    ∃ B58 C59 D60 a61 b62 c63 d64 : Fin 2,
      ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 E F G B58 C59 D60 a61 b62 c63 d64 := by
  have zero57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 :=
    old.outgoing.Gcut.symm.trans old.G_zero
  obtain ⟨hw,B58,C59,D60,early⟩ :=
    caps_phase57_seventeen_sixteen_eleven_nine_early_profile
      width rows hc base hb old.q57 zero57
  obtain ⟨a61,b62,c63,d64,late⟩ :=
    caps_phase61_eight_twelve_eleven_fourteen_fifteen_profile
      width rows hc base hb B58 early.q61
  exact ⟨B58,C59,D60,a61,b62,c63,d64,{
    prior := old
    early := early
    late := late
    old58 := old.prior.prior.b58_cut.trans early.cut58_six
    old59_one := old.prior.prior.c59_cut.trans early.cut59_six
    old60_zero := old.prior.prior.d60_cut.trans early.cut60_six }⟩

theorem caps_phase57_five_seventeen_sixteen_eleven_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16)
    (heleven : (rows.getD (base+55) []).getD 6 0=11) :
    ∃ m y v z u r s k : Fin 19,
    ∃ A B a b e alpha beta gamma b58 c59 d60 E F G B58 C59 D60 a61 b62 c63 d64 : Fin 2,
      ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 E F G B58 C59 D60 a61 b62 c63 d64 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,E,F,G,old⟩ :=
    Terminal57FiveSeventeenSixteenEleven.caps_phase57_five_seventeen_sixteen_eleven_profile
      width rows hc base hb hfive hseventeen hsixteen heleven
  obtain ⟨B58,C59,D60,a61,b62,c63,d64,p⟩ := profile_eleven_future
    width rows hc base hb m y v z u r s k
      A B a b e alpha beta gamma b58 c59 d60 E F G old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,E,F,G,
    B58,C59,D60,a61,b62,c63,d64,p⟩

theorem caps_phase57_five_seventeen_sixteen_eleven_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16)
    (heleven : (rows.getD (base+55) []).getD 6 0=11) :
    ((rows.getD (base+61) []).getD 5 0=14 ∨
      (rows.getD (base+61) []).getD 5 0=15) ∧
    9≤(rows.getD (base+65) []).getD 4 0 ∧
    (rows.getD (base+65) []).getD 4 0≤14 ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=1 ∧
    highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,E,F,G,
      B58,C59,D60,a61,b62,c63,d64,p⟩ :=
    caps_phase57_five_seventeen_sixteen_eleven_future_profile
      width rows hc base hb hfive hseventeen hsixteen heleven
  have sixth61 : (rows.getD (base+61) []).getD 5 0=14+B58.val :=
    take_value _ _ 6 5 (by decide) p.early.q61
  have sixthValues : (rows.getD (base+61) []).getD 5 0=14 ∨
      (rows.getD (base+61) []).getD 5 0=15 := by
    have h := B58.isLt
    omega
  have sum : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 7+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 7=1 := by
    rw [←p.early.Bcut,←p.early.Ccut]
    exact p.early.sum_one
  exact ⟨sixthValues,p.late.fifth65_bounds.1,p.late.fifth65_bounds.2,sum,
    p.late.cut63_five_zero,p.late.cut64_five_one⟩

theorem caps_phase57_five_seventeen_sixteen_future_residual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    ∃ m y v z u r s k : Fin 19,
    ∃ A B a b e alpha beta gamma b58 c59 d60 : Fin 2,
      Terminal57FiveSeventeenSixteenTail.ActualProfile width rows base m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 ∧
      ((r.val=13 ∧ alpha.val=0 ∧ k.val=15 ∧ gamma.val=1) ∨
        ∃ E F G B58 C59 D60 a61 b62 c63 d64 : Fin 2,
          ActualProfile width rows base m y v z u r s k
            A B a b e alpha beta gamma b58 c59 d60 E F G B58 C59 D60 a61 b62 c63 d64) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,tail,selection⟩ :=
    Terminal57FiveSeventeenSixteenEleven.caps_phase57_five_seventeen_sixteen_next_profile
      width rows hc base hb hfive hseventeen hsixteen
  refine ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,b58,c59,d60,tail,?_⟩
  rcases selection with right | left
  · exact Or.inl right
  · obtain ⟨E,F,G,old⟩ := left
    obtain ⟨B58,C59,D60,a61,b62,c63,d64,p⟩ := profile_eleven_future
      width rows hc base hb m y v z u r s k
        A B a b e alpha beta gamma b58 c59 d60 E F G old
    exact Or.inr ⟨E,F,G,B58,C59,D60,a61,b62,c63,d64,p⟩

#print axioms caps_phase57_seventeen_sixteen_eleven_nine_early_profile
#print axioms caps_phase61_eight_twelve_eleven_fourteen_fifteen_profile
#print axioms profile_eleven_future
#print axioms caps_phase57_five_seventeen_sixteen_eleven_future_profile
#print axioms caps_phase57_five_seventeen_sixteen_eleven_future_ports
#print axioms caps_phase57_five_seventeen_sixteen_future_residual
end W20ScalarT240.Terminal57FiveSeventeenSixteenElevenFuture
