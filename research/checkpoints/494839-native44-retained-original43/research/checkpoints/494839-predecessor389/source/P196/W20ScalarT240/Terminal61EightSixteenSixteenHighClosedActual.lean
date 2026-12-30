import P196.W20ScalarT240.Terminal61EightSixteenSixteenHighClosedAlgebra
import P196.W20ScalarT240.Terminal61EightSixteenTwelveClosedActual

namespace W20ScalarT240.Terminal61EightSixteenSixteenHighClosed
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

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take n=p) :
    ∃ v : Fin 19, v.val=(rows.getD t []).getD n 0 ∧
      (rows.getD t []).take (n+1)=p ++ [v.val] := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  let v0 := (rows.getD t []).getD n 0
  have raw : (rows.getD t []).take (n+1)=p ++ [v0] := by
    calc
      _ = (rows.getD t []).take n ++ [v0] := take_succ_getD _ n (by
        rw [ports.1]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw)
      _ = p ++ [v0] := congrArg (fun q : List Nat => q ++ [v0]) hp
  have vb : v0≤18 := ports.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨⟨v0,Nat.lt_succ_of_le vb⟩,rfl,raw⟩

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr


theorem caps_phase62_nine_zero_phase63_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (six62 : (rows.getD (base+62) []).getD 5 0=9)
    (zero62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=0)
    (q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,4])
    (zero63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0)
    (zero64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0) :
    False := by
  have edge62 := actual_edge width rows hc (base+62) (phase_lt base 62 hb (by decide))
  rw [(phase_facts base 62 hb (by decide)).2.1] at edge62
  have clock62 : clock (base+62)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance62 : advance (base+62)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have ports62 := edge_ports width (base+62) _ _ edge62
  have i5 : 5<(rows.getD (base+62) []).length := by rw [ports62.1]; omega
  have highDigit : highDigitAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 i5,six62,zero62]
  have image63 := shifted_cell width (base+62) _ _ edge62 clock62 advance62
    6 (by decide) (by omega)
  change (rows.getD (base+63) []).getD 6 0=
    lowDigitAt (rows.getD (base+62) []) (leftLow (base+62) (cut (base+62))) 6+
    highDigitAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5 at image63
  rw [highDigit] at image63
  have lower63 : 9≤(rows.getD (base+63) []).getD 6 0 := by omega
  obtain ⟨z,zval,seven63⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 6 hw7 _ q63
  change (rows.getD (base+63) []).take 7=[7,9,11,12,9,4,z.val] at seven63
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  change (rows.getD (base+64) []).take 7=
    (step 63 ((rows.getD (base+63) []).take 7) c.val).take 7 at out63
  rw [seven63] at out63
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 6 hw7 _ seven63 c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=
    (z.val+c.val)/10 at rec63
  have gate63 : (z.val+c.val)/10=0 := rec63.symm.trans zero63
  have zlower : 9≤z.val := by simpa only [zval] using lower63
  have hcBound := c.isLt
  have zNine : z.val=9 := by omega
  have cZero : c.val=0 := by omega
  have observed64 := take_value _ _ 7 6 (by decide) out63
  have image64 : (rows.getD (base+64) []).getD 6 0=z.val%10+(z.val+c.val)%10 :=
    observed64.trans (coordinate63_four z c)
  have value64 : (rows.getD (base+64) []).getD 6 0=18 := by
    simpa only [zNine,cZero] using image64
  have edge64 := actual_edge width rows hc (base+64) (phase_lt base 64 hb (by decide))
  have ports64 := edge_ports width (base+64) _ _ edge64
  have i6 : 6<(rows.getD (base+64) []).length := by rw [ports64.1]; omega
  have rec64 := highCarryAt_eq (rows.getD (base+64) []) (scalarCarry (base+64)) 6 i6
  rw [zero64,value64] at rec64
  omega

theorem caps_phase61_eight_sixteen_sixteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,16])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) : False := by
  obtain ⟨w,x,A61,B62,C63,D64,K65,high⟩ := history
  have wv : w.val=16 := high.wval.trans
    (take_value _ [7,6,8,16,16] 5 3 (by decide) entry)
  have xv : x.val=16 := high.xval.trans
    (take_value _ [7,6,8,16,16] 5 4 (by decide) entry)
  have ww : w=(16 : Fin 19) := Fin.ext wv
  have xx : x=(16 : Fin 19) := Fin.ext xv
  have AA : A61=(1 : Fin 2) := Fin.ext (high.acut.trans cut61)
  have q62five := high.q62
  rw [ww,xx,AA,row62_sixteen_one] at q62five
  have q63five := high.q63
  rw [ww,xx,AA,row63_sixteen_one] at q63five
  have q64raw := high.q64
  rw [ww,xx,AA,row64_sixteen_one] at q64raw
  have q65raw := high.q65
  rw [ww,xx,AA,row65_sixteen_one] at q65raw
  have third65 : (rows.getD (base+65) []).getD 2 0=8+(9+C63.val)/10 :=
    take_value _ [5,13,8+(9+C63.val)/10,
      ((9+C63.val)%10)%10+5+(9+C63.val)/10+((9+C63.val)%10+D64.val)/10]
      4 2 (by decide) q65raw
  have fourth65 : (rows.getD (base+65) []).getD 3 0=
      ((9+C63.val)%10)%10+5+(9+C63.val)/10+((9+C63.val)%10+D64.val)/10 :=
    take_value _ [5,13,8+(9+C63.val)/10,
      ((9+C63.val)%10)%10+5+(9+C63.val)/10+((9+C63.val)%10+D64.val)/10]
      4 3 (by decide) q65raw
  have port : Terminal65ThirteenFourthPorts.Port (8+(9+C63.val)/10)
      (((9+C63.val)%10)%10+5+(9+C63.val)/10+((9+C63.val)%10+D64.val)/10) K65.val := by
    simpa only [third65,fourth65,high.kcut] using high.later65.port
  have midPort : Terminal65ThirteenFourthPorts.Port
      (8+Terminal61EightSixteenTwelveClosed.carry63 0 C63.val)
      ((Terminal61EightSixteenTwelveClosed.middle64 0 C63.val)%10+5+
        Terminal61EightSixteenTwelveClosed.carry63 0 C63.val+
        (Terminal61EightSixteenTwelveClosed.middle64 0 C63.val+D64.val)/10) K65.val := by
    simpa only [Terminal61EightSixteenTwelveClosed.carry63,
      Terminal61EightSixteenTwelveClosed.middle64,Nat.zero_add,Nat.add_zero] using port
  obtain ⟨unused,C0,D0,K1⟩ :=
    Terminal61EightSixteenTwelveClosed.fourth_ports 0 C63 D64 K65 midPort
  have q64five : (rows.getD (base+64) []).take 5=[15,9,3,5,9] := by
    simpa only [C0] using q64raw
  have q65four : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    simpa only [C0,D0] using q65raw
  have cut63five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 :=
    high.ccut.symm.trans C0
  have cut64five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0 :=
    high.dcut.symm.trans D0
  have hw7 : 7≤width := high.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨t,tval,q62six⟩ := actual_extend width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ q62five
  change (rows.getD (base+62) []).take 6=[15,12,17,13,14,t.val] at q62six
  obtain ⟨z,zval,q63six⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63five
  change (rows.getD (base+63) []).take 6=[7,9,11,12,9,z.val] at q63six
  obtain ⟨v,vval,q64six⟩ := actual_extend width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64five
  change (rows.getD (base+64) []).take 6=[15,9,3,5,9,v.val] at q64six
  obtain ⟨u,uval,q65five⟩ := actual_extend width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 4 (by omega) _ q65four
  change (rows.getD (base+65) []).take 5=[5,13,8,14,u.val] at q65five

  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+63) []).take 6=
    (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
  rw [q62six] at out62
  have observed63 := take_value _ _ 6 5 (by decide) out62
  have image63 : z.val=(t.val+1)%10+4+(t.val+b.val)/10 :=
    zval.trans (observed63.trans
      (coordinate62 t b (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)))
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+64) []).take 6=
    (step 63 ((rows.getD (base+63) []).take 6) c.val).take 6 at out63
  rw [q63six] at out63
  have observed64 := take_value _ _ 6 5 (by decide) out63
  have image64 : v.val=(z.val+1)%10+(z.val+c.val)%10 :=
    vval.trans (observed64.trans (Terminal61EightSixteenTwelveClosed.coordinate63 z c))
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63six c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=
    (z.val+c.val)/10 at rec63
  have gate63 : (z.val+c.val)/10=0 := rec63.symm.trans cut63five
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+65) []).take 5=
    (step 64 ((rows.getD (base+64) []).take 6) d.val).take 5 at out64
  rw [q64six] at out64
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64six d dcut
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=
    (v.val+d.val)/10 at rec64
  have gate64 : (v.val+d.val)/10=0 := rec64.symm.trans cut64five
  have observed65 := take_value _ _ 5 4 (by decide) out64
  have image65 : u.val=v.val+9 := uval.trans (observed65.trans (Terminal61EightSixteenTwelveClosed.coordinate64 v d gate64))
  obtain ⟨w65,A65,B66,C67,D68,later65⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb q65four
  have actualCover : (rows.getD (base+65) []).getD 4 0∈[16,17,18] := by
    simpa only [later65.wval] using later65.selected
  have cover65 : u.val∈[16,17,18] := by simpa only [uval] using actualCover

  obtain ⟨choice,czero,vexact,dzero,uexact⟩ :=
    sixth_joint t z v u b c d image63 image64 image65 gate63 gate64 cover65
  have zero63six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0 :=
    ccut.symm.trans czero
  have zero64six : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0 :=
    dcut.symm.trans dzero
  rcases choice with ⟨texact,zexact⟩ | ⟨tnine,bzero,zfour⟩
  · have six62 : (rows.getD (base+62) []).getD 5 0=4 ∨
        (rows.getD (base+62) []).getD 5 0=13 := by
      simpa only [tval] using texact
    have literal63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,9] := by
      simpa only [zexact] using q63six
    have literal64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,9] := by
      simpa only [vexact] using q64six
    have literal65 : (rows.getD (base+65) []).take 5=[5,13,8,14,18] := by
      simpa only [uexact] using q65five
    exact Terminal61EightSixteenTwelveClosed.caps_phase62_four_thirteen_phase65_eighteen_excluded
      width rows hc base hb hw7 six62 literal63 literal64 zero63six zero64six literal65
  · have six62 : (rows.getD (base+62) []).getD 5 0=9 := tval.symm.trans tnine
    have literal63 : (rows.getD (base+63) []).take 6=[7,9,11,12,9,4] := by
      simpa only [zfour] using q63six
    exact caps_phase62_nine_zero_phase63_four_excluded width rows hc base hb hw7
      six62 (bcut.symm.trans bzero) literal63 zero63six zero64six

theorem caps_phase61_eight_sixteen_sixteen_cut5_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,16])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 := by
  have edge61 := actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide))
  have ports61 := edge_ports width (base+61) _ _ edge61
  have bound : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5≤1 :=
    ports61.2.2.2.2.1 5
  by_cases zero : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0
  · exact zero
  · have one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1 := by omega
    exact False.elim
      (caps_phase61_eight_sixteen_sixteen_high_excluded width rows hc base hb entry one history)

#print axioms caps_phase62_nine_zero_phase63_four_excluded
#print axioms caps_phase61_eight_sixteen_sixteen_high_excluded
#print axioms caps_phase61_eight_sixteen_sixteen_cut5_zero
end W20ScalarT240.Terminal61EightSixteenSixteenHighClosed
