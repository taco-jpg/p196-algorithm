import P196.W20ScalarT240.Terminal61EightSixteenTenSixthAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthActual
import P196.W20ScalarT240.Terminal64Five65NineExcluded
import P196.W20ScalarT240.Terminal65ThirteenEightTenFifthActual
import P196.W20ScalarT240.Terminal60SevenNineTenUpperActual

namespace W20ScalarT240.Terminal61EightSixteenTenSixth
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

structure FiveProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b d : Fin 2) : Prop where
  history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
    Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K
  later65 : ∃ x : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightTenFifth.ActualProfile rows base x A B C D
  width_seven : 7≤width
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,10]
  q62 : (rows.getD (base+62) []).take 5=[15,12,17,13,2]
  q63 : (rows.getD (base+63) []).take 5=[7,9,11,12,6]
  q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,14]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,10]
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1
  cut63_five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=1
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0

private theorem actual_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,10])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    ∃ b d : Fin 2, FiveProfile width rows base b d := by
  obtain ⟨w,x,A61,B62,C63,D64,K65,high⟩ := history
  have wv : w.val=16 := high.wval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,10] 5 3 (by decide) entry)
  have xv : x.val=10 := high.xval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,10] 5 4 (by decide) entry)
  have hw : w=(16 : Fin 19) := Fin.ext wv
  have hx : x=(10 : Fin 19) := Fin.ext xv
  have q62raw := high.q62
  rw [hw,hx,row62_ten] at q62raw
  have q63raw := high.q63
  rw [hw,hx,row63_ten] at q63raw
  have q64raw := high.q64
  rw [hw,hx,row64_ten] at q64raw
  have q65raw := high.q65
  rw [hw,hx,row65_ten] at q65raw
  have value65third := take_value _ _ 4 2 (by decide) q65raw
  change (rows.getD (base+65) []).getD 2 0=8 at value65third
  have value65fourth := take_value _ _ 4 3 (by decide) q65raw
  change (rows.getD (base+65) []).getD 3 0=7+2*A61.val+C63.val at value65fourth
  have port : Terminal65ThirteenFourthPorts.Port 8
      (7+2*A61.val+C63.val) K65.val := by
    simpa only [value65third,value65fourth,high.kcut] using high.later65.port
  obtain ⟨Aone,choice⟩ := fourth_ports A61 C63 K65 port
  have value64fourth : (rows.getD (base+64) []).getD 3 0=5 :=
    take_value _ [15,9,3,5,11+2*A61.val+C63.val] 5 3 (by decide) q64raw
  have CK : C63.val=1 ∧ K65.val=0 := by
    rcases choice with ⟨Czero,Kone⟩ | pair
    · have q65nine : (rows.getD (base+65) []).take 4=[5,13,8,9] := by
        simpa only [Aone,Czero] using q65raw
      exact False.elim
        (Terminal64Five65NineExcluded.caps_phase64_five_phase65_nine_excluded
          width rows hc base hb
          (Nat.le_trans (by decide : 6≤7) high.width_seven) value64fourth q65nine)
    · exact pair
  have q62 : (rows.getD (base+62) []).take 5=[15,12,17,13,2] := by
    simpa only [Aone] using q62raw
  have q63 : (rows.getD (base+63) []).take 5=[7,9,11,12,6] := by
    simpa only [Aone] using q63raw
  have q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,14] := by
    simpa only [Aone,CK.1] using q64raw
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,10] := by
    simpa only [Aone,CK.1] using q65raw
  obtain ⟨v,A65,B66,C67,D68,later⟩ :=
    Terminal65ThirteenEightTenFifth.caps_phase65_thirteen_eight_ten_fifth_profile
      width rows hc base hb q65
  exact ⟨B62,D64,{
    history := ⟨w,x,A61,B62,C63,D64,K65,high⟩
    later65 := ⟨v,A65,B66,C67,D68,later⟩
    width_seven := high.width_seven
    bcut := high.bcut
    dcut := high.dcut
    q61 := entry
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61_five := high.acut.symm.trans Aone
    cut63_five := high.ccut.symm.trans CK.1
    cut65_four := high.kcut.symm.trans CK.2 }⟩

structure SixthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (oldB oldD : Fin 2) (y t z : Fin 19) (a b c : Fin 2) : Prop where
  prior : FiveProfile width rows base oldB oldD
  yval : y.val=(rows.getD (base+61) []).getD 5 0
  tval : t.val=(rows.getD (base+62) []).getD 5 0
  zval : z.val=(rows.getD (base+63) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,16,10,y.val]
  q62 : (rows.getD (base+62) []).take 6=[15,12,17,13,2,t.val]
  q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,6,z.val]
  forward61 : (rows.getD (base+62) []).take 6=
    (step 61 [7,6,8,16,10,y.val] a.val).take 6
  forward62 : (rows.getD (base+63) []).take 6=
    (step 62 [15,12,17,13,2,t.val] b.val).take 6
  source_gate : (y.val+a.val)/10=1
  cut62_link : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=
    (t.val+b.val)/10
  high63 : (z.val+c.val)/10=1
  lower : 13≤y.val

private theorem actual_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (oldB oldD : Fin 2) (p : FiveProfile width rows base oldB oldD) :
    ∃ y t z : Fin 19, ∃ a b c : Fin 2,
      SixthProfile width rows base oldB oldD y t z a b c := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  obtain ⟨y,yval,q61⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ p.q61
  change (rows.getD (base+61) []).take 6=[7,6,8,16,10,y.val] at q61
  obtain ⟨t,tval,q62⟩ := actual_extend width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ p.q62
  change (rows.getD (base+62) []).take 6=[15,12,17,13,2,t.val] at q62
  obtain ⟨z,zval,q63⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ p.q63
  change (rows.getD (base+63) []).take 6=[7,9,11,12,6,z.val] at q63
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+62) []).take 6=
    (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
  rw [q61] at out61
  have observed62 := take_value _ _ 6 5 (by decide) out61
  have image62 : t.val=(y.val+1)%10+(y.val+a.val)%10 :=
    tval.trans (observed62.trans (coordinate61 y a))
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ q61 a acut
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=
    (y.val+a.val)/10 at rec61
  have sourceGate : (y.val+a.val)/10=1 := rec61.symm.trans p.cut61_five
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+63) []).take 6=
    (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
  rw [q62] at out62
  have observed63 := take_value _ _ 6 5 (by decide) out62
  have image63 : z.val=t.val%10+2+(t.val+b.val)/10 :=
    zval.trans (observed63.trans
      (coordinate62 t b (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)))
  have rec62 := actual_cut width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ q62 b bcut
  change highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=
    (t.val+b.val)/10 at rec62
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (phase_lt base 63 hb (by decide)))
  let c0 := highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  have cb : c0≤1 := ports63.2.2.2.2.1 6
  let c : Fin 2 := ⟨c0,Nat.lt_succ_of_le cb⟩
  have ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6 := rfl
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=
    (z.val+c.val)/10 at rec63
  have high63 : (z.val+c.val)/10=1 := rec63.symm.trans p.cut63_five
  have lower := source_lower y t z a b c sourceGate image62 image63 high63
  exact ⟨y,t,z,a,b,c,{
    prior := p
    yval := yval
    tval := tval
    zval := zval
    acut := acut
    bcut := bcut
    ccut := ccut
    q61 := q61
    q62 := q62
    q63 := q63
    forward61 := out61
    forward62 := out62
    source_gate := sourceGate
    cut62_link := rec62
    high63 := high63
    lower := lower }⟩

theorem caps_phase61_eight_sixteen_ten_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,10])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    ∃ oldB oldD : Fin 2, ∃ y t z : Fin 19, ∃ a b c : Fin 2,
      SixthProfile width rows base oldB oldD y t z a b c := by
  obtain ⟨oldB,oldD,five⟩ := actual_five_profile width rows hc base hb q61 history
  obtain ⟨y,t,z,a,b,c,six⟩ := actual_sixth_profile width rows hc base hb oldB oldD five
  exact ⟨oldB,oldD,y,t,z,a,b,c,six⟩

theorem caps_phase61_eight_sixteen_ten_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,10])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) :
    13≤(rows.getD (base+61) []).getD 5 0 := by
  obtain ⟨oldB,oldD,y,t,z,a,b,c,p⟩ :=
    caps_phase61_eight_sixteen_ten_sixth_profile width rows hc base hb q61 history
  simpa only [p.yval] using p.lower

theorem caps_phase60_seven_phase61_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q60 : (rows.getD (base+60) []).take 4=[11,14,10,7])
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,10])
    (history : ∃ w x : Fin 19, ∃ A B C D K : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K) : False := by
  have hw7 : 7≤width := by
    obtain ⟨w,x,A,B,C,D,K,p⟩ := history
    exact p.width_seven
  have upper := Terminal60SevenNineTenUpper.caps_phase60_seven_nine_ten_next_upper
    width rows hc base hb hw7 q60 10 (Or.inr rfl) q61
  have lower := caps_phase61_eight_sixteen_ten_sixth_lower
    width rows hc base hb q61 history
  omega

#print axioms caps_phase61_eight_sixteen_ten_sixth_profile
#print axioms caps_phase61_eight_sixteen_ten_sixth_lower
#print axioms caps_phase60_seven_phase61_ten_excluded
end W20ScalarT240.Terminal61EightSixteenTenSixth
