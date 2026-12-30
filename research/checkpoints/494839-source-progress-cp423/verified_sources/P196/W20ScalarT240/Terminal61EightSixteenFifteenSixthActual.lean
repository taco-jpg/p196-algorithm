import P196.W20ScalarT240.Terminal61EightSixteenFifteenSixthAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthActual
import P196.W20ScalarT240.Terminal64Five65NineExcluded
import P196.W20ScalarT240.Terminal61FourteenEightFourClosedActual

namespace W20ScalarT240.Terminal61EightSixteenFifteenSixth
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

theorem caps_phase64_fourteen_nine_phase65_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (fifth : (rows.getD (base+64) []).getD 4 0=14)
    (sixth : (rows.getD (base+64) []).getD 5 0=9)
    (cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0)
    (cut65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=0) :
    False := by
  have facts63 := phase_facts base 63 hb (by decide)
  have facts64 := phase_facts base 64 hb (by decide)
  have edge64 : edgeB width (base+64) (rows.getD (base+64) [])
      (rows.getD (base+65) [])=true := by
    simpa only [facts64.2.1] using
      actual_edge width rows hc (base+64) facts64.1
  have ports64 := edge_ports width (base+64) _ _ edge64
  have index5 : 5<(rows.getD (base+64) []).length := by
    rw [ports64.1]
    omega
  have index4 : 4<(rows.getD (base+64) []).length := by omega
  have low5 : lowCarryAt (rows.getD (base+64) [])
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    rw [lowCarryAt_succ _ _ 4 index4,fifth]
    have lowBound := ports64.2.2.2.1 4
    omega
  have low6 : lowCarryAt (rows.getD (base+64) [])
      (leftLow (base+64) (cut (base+64))) 6=1 := by
    rw [lowCarryAt_succ _ _ 5 index5,sixth,low5]
  have previous : highDigitAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 index5,sixth,cut64]
  have edge63 : edgeB width (base+64-1) (rows.getD (base+63) [])
      (rows.getD (base+64) [])=true := by
    have time : base+64-1=base+63 := by omega
    rw [time]
    simpa only [facts63.2.1] using
      actual_edge width rows hc (base+63) facts63.1
  have clock63 : clock (base+64-1)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance63 : advance (base+64-1)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have clock64 : clock (base+64)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have advance64 : advance (base+64)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (rows.getD (base+63) []) (rows.getD (base+64) []) (rows.getD (base+65) [])
    edge63 edge64 clock63 advance63 clock64 advance64 6 (by decide) hw6
    low6 cut64 (by simpa only [facts64.2.1] using cut65) previous

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y t z v u : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
    Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base w A B C D
  width7 : 7≤width
  yval : y.val=(rows.getD (base+61) []).getD 5 0
  tval : t.val=(rows.getD (base+62) []).getD 5 0
  zval : z.val=(rows.getD (base+63) []).getD 5 0
  vval : v.val=(rows.getD (base+64) []).getD 5 0
  uval : u.val=(rows.getD (base+65) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,16,15,y.val]
  q62 : (rows.getD (base+62) []).take 6=[15,12,17,13,11,t.val]
  q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,6,z.val]
  q64 : (rows.getD (base+64) []).take 6=[15,9,3,5,14,v.val]
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,u.val]
  cut61five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0
  cut62five : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=(t.val+b.val)/10
  cut63five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1
  cut64five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0
  cut65four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0
  selected : SixthPort y a t z c v d u
  notFour : u.val≠4

theorem caps_phase61_eight_sixteen_fifteen_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,15])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    ∃ y t z v u : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base y t z v u a b c d := by
  obtain ⟨w,x,A61,B62,C63,D64,K65,high⟩ := history
  have wv : w.val=16 := high.wval.trans
    (take_value _ [7,6,8,16,15] 5 3 (by decide) entry)
  have xv : x.val=15 := high.xval.trans
    (take_value _ [7,6,8,16,15] 5 4 (by decide) entry)
  have ww : w=(16 : Fin 19) := Fin.ext wv
  have xx : x=(15 : Fin 19) := Fin.ext xv
  have q62raw := high.q62
  rw [ww,xx,row62_fifteen] at q62raw
  have q63raw := high.q63
  rw [ww,xx,row63_fifteen] at q63raw
  have q64raw := high.q64
  rw [ww,xx,row64_fifteen] at q64raw
  have q65raw := high.q65
  rw [ww,xx,row65_fifteen] at q65raw
  have third65 : (rows.getD (base+65) []).getD 2 0=8 :=
    take_value _ [5,13,8,9+2*A61.val+C63.val] 4 2 (by decide) q65raw
  have fourth65 : (rows.getD (base+65) []).getD 3 0=9+2*A61.val+C63.val :=
    take_value _ [5,13,8,9+2*A61.val+C63.val] 4 3 (by decide) q65raw
  have port : Terminal65ThirteenFourthPorts.Port 8
      (9+2*A61.val+C63.val) K65.val := by
    simpa only [third65,fourth65,high.kcut] using high.later65.port
  obtain ⟨A0,choices⟩ := fourth_ports A61 C63 K65 port
  have hw7 : 7≤width := high.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have CK : C63.val=1 ∧ K65.val=0 := by
    rcases choices with nine | ten
    · have four64 : (rows.getD (base+64) []).getD 3 0=5 :=
        take_value _ [15,9,3,5,13+2*A61.val+C63.val] 5 3 (by decide) q64raw
      have nine65 : (rows.getD (base+65) []).take 4=[5,13,8,9] := by
        simpa only [A0,nine.1] using q65raw
      exact False.elim (Terminal64Five65NineExcluded.caps_phase64_five_phase65_nine_excluded
        width rows hc base hb hw6 four64 nine65)
    · exact ten
  have q62five : (rows.getD (base+62) []).take 5=[15,12,17,13,11] := by
    simpa only [A0] using q62raw
  have q63five : (rows.getD (base+63) []).take 5=[7,9,11,12,6] := by
    simpa only [A0] using q63raw
  have q64five : (rows.getD (base+64) []).take 5=[15,9,3,5,14] := by
    simpa only [A0,CK.1] using q64raw
  have q65four : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [A0,CK.1] using q65raw
  have zero61five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 :=
    high.acut.symm.trans A0
  have one63five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1 :=
    high.ccut.symm.trans CK.1

  obtain ⟨y,yval,q61six⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ entry
  change (rows.getD (base+61) []).take 6=[7,6,8,16,15,y.val] at q61six
  obtain ⟨t,tval,q62six⟩ := actual_extend width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ q62five
  change (rows.getD (base+62) []).take 6=[15,12,17,13,11,t.val] at q62six
  obtain ⟨z,zval,q63six⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63five
  change (rows.getD (base+63) []).take 6=[7,9,11,12,6,z.val] at q63six
  obtain ⟨v,vval,q64six⟩ := actual_extend width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64five
  change (rows.getD (base+64) []).take 6=[15,9,3,5,14,v.val] at q64six
  obtain ⟨u,uval,q65five⟩ := actual_extend width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 4 (by omega) _ q65four
  change (rows.getD (base+65) []).take 5=[5,13,8,10,u.val] at q65five

  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+62) []).take 6=
    (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
  rw [q61six] at out61
  have observed62 := take_value _ _ 6 5 (by decide) out61
  have image62 : t.val=(y.val+1)%10+(y.val+a.val)%10 :=
    tval.trans (observed62.trans (coordinate61 y a))
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ q61six a acut
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=
    (y.val+a.val)/10 at rec61
  have gate61 : (y.val+a.val)/10=0 := rec61.symm.trans zero61five
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+63) []).take 6=
    (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
  rw [q62six] at out62
  have observed63 := take_value _ _ 6 5 (by decide) out62
  have image63 : z.val=(t.val+1)%10+1+(t.val+b.val)/10 :=
    zval.trans (observed63.trans
      (coordinate62 t b (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)))
  have rec62 := actual_cut width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ q62six b bcut
  change highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=
    (t.val+b.val)/10 at rec62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+64) []).take 6=
    (step 63 ((rows.getD (base+63) []).take 6) c.val).take 6 at out63
  rw [q63six] at out63
  have observed64 := take_value _ _ 6 5 (by decide) out63
  have image64 : v.val=z.val%10+(z.val+c.val)%10 :=
    vval.trans (observed64.trans (coordinate63 z c))
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63six c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=
    (z.val+c.val)/10 at rec63
  have gate63 : (z.val+c.val)/10=1 := rec63.symm.trans one63five
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+65) []).take 5=
    (step 64 ((rows.getD (base+64) []).take 6) d.val).take 5 at out64
  rw [q64six] at out64
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64six d dcut
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=
    (v.val+d.val)/10 at rec64
  have observed65 := take_value _ _ 5 4 (by decide) out64
  have image65 : u.val=(v.val+1)%10+4+(v.val+d.val)/10 :=
    uval.trans (observed65.trans
      (coordinate64 v d (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ d.isLt)))
  obtain ⟨w65,A65,B66,C67,D68,later65⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb q65four
  have actualCover : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] := by
    simpa only [later65.wval] using later65.selected
  have cover65 : u.val∈[1,2,3,4,6,7,8,9] := by simpa only [uval] using actualCover
  have joint := sixth_joint y t z v u a b c d
    image62 image63 image64 image65 gate61 gate63 cover65

  have notFour : u.val≠4 := by
    intro four
    obtain ⟨vNine,dZero⟩ := four_source y a t z c v d u
      (Nat.le_of_lt_succ c.isLt) joint four
    have entry65 : (rows.getD (base+65) []).take 5=[5,13,8,10,4] := by
      simpa only [four] using q65five
    have zero65five :=
      Terminal61FourteenEightFourClosed.caps_phase65_thirteen_eight_ten_four_cut5_zero
        width rows hc base hb entry65
    have fifth64 : (rows.getD (base+64) []).getD 4 0=14 :=
      take_value _ [15,9,3,5,14,v.val] 6 4 (by decide) q64six
    have sixth64 : (rows.getD (base+64) []).getD 5 0=9 := vval.symm.trans vNine
    exact caps_phase64_fourteen_nine_phase65_low_excluded width rows hc base hb hw6
      fifth64 sixth64 (dcut.symm.trans dZero) zero65five
  have zero64five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0 :=
    rec64.trans (old64_zero y a t z c v d u
      (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt) joint)
  exact ⟨y,t,z,v,u,a,b,c,d,{
    prior := ⟨w,x,A61,B62,C63,D64,K65,high⟩
    later65 := ⟨w65,A65,B66,C67,D68,later65⟩
    width7 := hw7
    yval := yval
    tval := tval
    zval := zval
    vval := vval
    uval := uval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61six
    q62 := q62six
    q63 := q63six
    q64 := q64six
    q65 := q65five
    cut61five := zero61five
    cut62five := rec62
    cut63five := one63five
    cut64five := zero64five
    cut65four := high.kcut.symm.trans CK.2
    selected := joint
    notFour := notFour
  }⟩

theorem caps_phase61_eight_sixteen_fifteen_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,15])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    (rows.getD (base+61) []).getD 5 0∈[3,8] ∧
      (rows.getD (base+65) []).getD 4 0∈[6,7,8] := by
  obtain ⟨y,t,z,v,u,a,b,c,d,profile⟩ :=
    caps_phase61_eight_sixteen_fifteen_sixth_profile width rows hc base hb entry history
  have chosen := nonfour_values y a t z c v d u
    (Nat.le_of_lt_succ c.isLt) profile.selected profile.notFour
  simpa only [profile.yval,profile.uval] using chosen

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

theorem caps_phase60_seven_phase61_fifteen_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (entry61 : (rows.getD (base+61) []).take 5=[7,6,8,16,15]) :
    5≤(rows.getD (base+61) []).getD 5 0 := by
  let src := rows.getD (base+60) []
  let dst := rows.getD (base+61) []
  let l := leftLow (base+60) (cut (base+60))
  let c := scalarCarry (base+60)
  have facts60 := phase_facts base 60 hb (by decide)
  have he : edgeB width (base+60) src dst=true := by
    have edge := actual_edge width rows hc (base+60) facts60.1
    rw [facts60.2.1] at edge
    exact edge
  have hg : clock (base+60)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have ha : advance (base+60)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have ports := edge_ports width (base+60) src dst he
  have i3 : 3<src.length := by rw [ports.1]; omega
  have i4 : 4<src.length := by rw [ports.1]; omega
  have i5 : 5<src.length := by rw [ports.1]; omega
  have source4 : src.getD 3 0=7 :=
    take_value _ [11,14,10,7] 4 3 (by decide) entry60
  have value4 : dst.getD 3 0=16 :=
    take_value _ [7,6,8,16,15] 5 3 (by decide) entry61
  have value5 : dst.getD 4 0=15 :=
    take_value _ [7,6,8,16,15] 5 4 (by decide) entry61
  have low3 : lowCarryAt src l 3≤1 := ports.2.2.2.1 3
  have low4rec := lowCarryAt_succ src l 3 i3
  rw [source4] at low4rec
  change lowCarryAt src l 4=(7+lowCarryAt src l 3)/10 at low4rec
  have low4 : lowCarryAt src l 4=0 := by
    rw [low4rec]
    exact Nat.div_eq_of_lt (by omega)
  let p := src.getD 4 0
  let v := src.getD 5 0
  let e := highCarryAt src c 5
  let f := highCarryAt src c 6
  have pb : p≤18 := getD_bound src ports.2.2.1 4
  have vb : v≤18 := getD_bound src ports.2.2.1 5
  have eb : e≤1 := ports.2.2.2.2.1 5
  have fb : f≤1 := ports.2.2.2.2.1 6
  have low5 : lowCarryAt src l 5=p/10 := by
    rw [lowCarryAt_succ src l 4 i4,low4,Nat.add_zero]
  have carry4 := highCarryAt_eq src c 4 i4
  change highCarryAt src c 4=(p+e)/10 at carry4
  have link := highCarryAt_eq src c 5 i5
  change e=(v+f)/10 at link
  have image4 := moving_cell width (base+60) src dst he hg ha 3 (by omega)
  rw [value4,lowDigitAt_eq src l 4 i4,highDigitAt_eq src c 3 i3,
    low4,source4,carry4] at image4
  change 16=p%10+(7+(p+e)/10)%10 at image4
  have image5 := moving_cell width (base+60) src dst he hg ha 4 (by omega)
  rw [value5,lowDigitAt_eq src l 5 i5,highDigitAt_eq src c 4 i4,low5] at image5
  change 15=(v+p/10)%10+(p+e)%10 at image5
  have sourceValues := incoming60_sixth p v e f pb vb eb fb image4 image5 link
  have highLower : 5≤(v+f)%10 := by
    rcases sourceValues with six | fifteen
    · rw [six]
      have remainder : (6+f)%10=6+f := Nat.mod_eq_of_lt (by omega)
      rw [remainder]
      omega
    · rw [fifteen]
      have remainder : (15+f)%10=5+f := by omega
      rw [remainder]
      omega
  have image6 := moving_cell width (base+60) src dst he hg ha 5 (by omega)
  rw [highDigitAt_eq src c 5 i5] at image6
  change dst.getD 5 0=lowDigitAt src l 6+(v+f)%10 at image6
  change 5≤dst.getD 5 0
  omega

theorem caps_phase60_seven_phase61_fifteen_sixth_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (entry61 : (rows.getD (base+61) []).take 5=[7,6,8,16,15])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    ∃ y t z v u : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base y t z v u a b c d ∧
      (rows.getD (base+61) []).getD 5 0=8 ∧
      highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1 := by
  obtain ⟨y,t,z,v,u,a,b,c,d,profile⟩ :=
    caps_phase61_eight_sixteen_fifteen_sixth_profile width rows hc base hb entry61 history
  have lower := caps_phase60_seven_phase61_fifteen_sixth_lower
    width rows hc base hb profile.width7 entry60 entry61
  have selected := nonfour_values y a t z c v d u
    (Nat.le_of_lt_succ c.isLt) profile.selected profile.notFour
  have yvalues := selected.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at yvalues
  have yEight : y.val=8 := by
    rw [←profile.yval] at lower
    omega
  have tLower : 17≤t.val := by
    have port := profile.selected
    unfold SixthPort at port
    rcases port with first | second | third <;> omega
  have cut62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1 := by
    rw [profile.cut62five]
    have tb := t.isLt
    have bb := b.isLt
    omega
  exact ⟨y,t,z,v,u,a,b,c,d,profile,profile.yval.symm.trans yEight,cut62⟩

#print axioms caps_phase64_fourteen_nine_phase65_low_excluded
#print axioms caps_phase61_eight_sixteen_fifteen_sixth_profile
#print axioms caps_phase61_eight_sixteen_fifteen_sixth_values
#print axioms caps_phase60_seven_phase61_fifteen_sixth_lower
#print axioms caps_phase60_seven_phase61_fifteen_sixth_eight_profile
end W20ScalarT240.Terminal61EightSixteenFifteenSixth
