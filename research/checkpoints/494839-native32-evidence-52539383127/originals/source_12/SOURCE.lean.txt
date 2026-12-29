import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenSixthAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFiveActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenSixth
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
    (b : Fin 2) : Prop where
  history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
    Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w A B C D
  width_seven : 7≤width
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9]
  q62 : (rows.getD (base+62) []).take 5=[15,12,17,13,0]
  q63 : (rows.getD (base+63) []).take 5=[7,9,11,12,4]
  q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,9]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,14]
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1
  cut63_five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0
  cut64_five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1
  fifth65 : (rows.getD (base+65) []).getD 4 0∈[16,17,18]

private theorem actual_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+61) []).take 5=[7,6,8,16,9])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k) :
    ∃ b : Fin 2, FiveProfile width rows base b := by
  obtain ⟨w,x,A61,B62,C63,D64,K65,high⟩ := history
  have wv : w.val=16 := high.wval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,9] 5 3 (by decide) entry)
  have xv : x.val=9 := high.xval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,9] 5 4 (by decide) entry)
  have hw : w=(16 : Fin 19) := Fin.ext wv
  have hx : x=(9 : Fin 19) := Fin.ext xv
  have hA : A61=(1 : Fin 2) := Fin.ext (high.acut.trans cut61)
  have q62 := high.q62
  rw [hw,hx,hA,Terminal56SixSixteenTwelveTenSixtyFive.row62_nine] at q62
  have q63 := high.q63
  rw [hw,hx,hA,Terminal56SixSixteenTwelveTenSixtyFive.row63_nine] at q63
  have q64raw := high.q64
  rw [hw,hx,hA,Terminal56SixSixteenTwelveTenSixtyFive.row64_nine] at q64raw
  have q65raw := high.q65
  rw [hw,hx,hA,Terminal56SixSixteenTwelveTenSixtyFive.row65_nine] at q65raw
  have value65third := take_value _ _ 4 2 (by decide) q65raw
  change (rows.getD (base+65) []).getD 2 0=8 at value65third
  have value65fourth := take_value _ _ 4 3 (by decide) q65raw
  change (rows.getD (base+65) []).getD 3 0=
    (9+C63.val)%10+5+(9+C63.val+D64.val)/10 at value65fourth
  have port : Terminal65ThirteenFourthPorts.Port 8
      ((9+C63.val)%10+5+(9+C63.val+D64.val)/10) K65.val := by
    simpa only [value65third,value65fourth,high.kcut] using high.later65.port
  obtain ⟨Czero,Dzero,Kone⟩ :=
    Terminal56SixSixteenTwelveTenSixtyFive.fourth_ports C63 D64 K65 port
  have q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,9] := by
    simpa only [Czero] using q64raw
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    simpa only [Czero,Dzero] using q65raw
  obtain ⟨v,A65,B66,C67,D68,later⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb q65
  have fifth65 : (rows.getD (base+65) []).getD 4 0∈[16,17,18] := by
    simpa only [later.wval] using later.selected
  exact ⟨B62,{
    history := ⟨w,x,A61,B62,C63,D64,K65,high⟩
    later65 := ⟨v,A65,B66,C67,D68,later⟩
    width_seven := high.width_seven
    bcut := high.bcut
    q61 := entry
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61_five := cut61
    cut63_five := high.ccut.symm.trans Czero
    cut64_five := high.dcut.symm.trans Dzero
    cut65_four := high.kcut.symm.trans Kone
    fifth65 := fifth65 }⟩

structure SixthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y t z v x : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ B : Fin 2, FiveProfile width rows base B
  later65 : ∃ B C D : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base x e B C D
  yval : y.val=(rows.getD (base+61) []).getD 5 0
  tval : t.val=(rows.getD (base+62) []).getD 5 0
  zval : z.val=(rows.getD (base+63) []).getD 5 0
  vval : v.val=(rows.getD (base+64) []).getD 5 0
  xval : x.val=(rows.getD (base+65) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6
  ecut : e.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,16,9,y.val]
  q62 : (rows.getD (base+62) []).take 6=[15,12,17,13,0,t.val]
  q63 : (rows.getD (base+63) []).take 6=[7,9,11,12,4,z.val]
  q64 : (rows.getD (base+64) []).take 6=[15,9,3,5,9,v.val]
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,14,x.val]
  forward61 : (rows.getD (base+62) []).take 6=
    (step 61 [7,6,8,16,9,y.val] a.val).take 6
  forward62 : (rows.getD (base+63) []).take 6=
    (step 62 [15,12,17,13,0,t.val] b.val).take 6
  forward63 : (rows.getD (base+64) []).take 6=
    (step 63 [7,9,11,12,4,z.val] c.val).take 6
  forward64 : (rows.getD (base+65) []).take 5=
    (step 64 [15,9,3,5,9,v.val] d.val).take 5
  source_gate : (y.val+a.val)/10=1
  cut62_link : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=
    (t.val+b.val)/10
  zero63 : (z.val+c.val)/10=0
  zero64 : (v.val+d.val)/10=0
  selected : SixthPort y a c d z v x
  cut62_values :
    (y.val=11 → highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=0) ∧
    (y.val=15 ∨ y.val=16 →
      highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1)

private theorem actual_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (B : Fin 2) (p : FiveProfile width rows base B) :
    ∃ y t z v x : Fin 19, ∃ a b c d e : Fin 2,
      SixthProfile width rows base y t z v x a b c d e := by
  obtain ⟨x,e,B66,C67,D68,later⟩ := p.later65
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  obtain ⟨y,yval,q61⟩ := actual_extend width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ p.q61
  change (rows.getD (base+61) []).take 6=[7,6,8,16,9,y.val] at q61
  obtain ⟨t,tval,q62⟩ := actual_extend width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ p.q62
  change (rows.getD (base+62) []).take 6=[15,12,17,13,0,t.val] at q62
  obtain ⟨z,zval,q63⟩ := actual_extend width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ p.q63
  change (rows.getD (base+63) []).take 6=[7,9,11,12,4,z.val] at q63
  obtain ⟨v,vval,q64⟩ := actual_extend width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ p.q64
  change (rows.getD (base+64) []).take 6=[15,9,3,5,9,v.val] at q64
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
  have image63 : z.val=t.val%10+(t.val+b.val)/10 :=
    zval.trans (observed63.trans
      (coordinate62 t b (Nat.le_of_lt_succ t.isLt) (Nat.le_of_lt_succ b.isLt)))
  have rec62 := actual_cut width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 5 hw6 _ q62 b bcut
  change highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=
    (t.val+b.val)/10 at rec62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  change (rows.getD (base+64) []).take 6=
    (step 63 ((rows.getD (base+63) []).take 6) c.val).take 6 at out63
  rw [q63] at out63
  have observed64 := take_value _ _ 6 5 (by decide) out63
  have image64 : v.val=z.val%10+(z.val+c.val)%10 :=
    vval.trans (observed64.trans (coordinate63 z c))
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=
    (z.val+c.val)/10 at rec63
  have zero63 : (z.val+c.val)/10=0 := rec63.symm.trans p.cut63_five
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  change (rows.getD (base+65) []).take 5=
    (step 64 ((rows.getD (base+64) []).take 6) d.val).take 5 at out64
  rw [q64] at out64
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 5 hw6 _ q64 d dcut
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=
    (v.val+d.val)/10 at rec64
  have zero64 : (v.val+d.val)/10=0 := rec64.symm.trans p.cut64_five
  have observed65 := take_value _ _ 5 4 (by decide) out64
  have image65 : x.val=v.val+9 :=
    later.wval.trans (observed65.trans
      (coordinate64 v d zero64))
  have selected := sixth_certificate y t z v x a b c d
    sourceGate image62 image63 image64 image65 zero63 zero64 later.selected
  have middle := middle_cut y t a b image62
  have cut62values :
      (y.val=11 → highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=0) ∧
      (y.val=15 ∨ y.val=16 →
        highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5=1) :=
    ⟨fun hy => rec62.trans (middle.1 hy),fun hy => rec62.trans (middle.2 hy)⟩
  exact ⟨y,t,z,v,x,a,b,c,d,e,{
    prior := ⟨B,p⟩
    later65 := ⟨B66,C67,D68,later⟩
    yval := yval
    tval := tval
    zval := zval
    vval := vval
    xval := later.wval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := later.acut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := later.q65
    forward61 := out61
    forward62 := out62
    forward63 := out63
    forward64 := out64
    source_gate := sourceGate
    cut62_link := rec62
    zero63 := zero63
    zero64 := zero64
    selected := selected
    cut62_values := cut62values }⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (y t z v x : Fin 19) (a b c d e : Fin 2) : Prop where
  original : ∃ B : Fin 2,
    Terminal56SixSixteenTwelveTenSixtyFive.ActualProfile width rows base B
  sixth : SixthProfile width rows base y t z v x a b c d e

/-- The same original12/source53sixth10 caller, retaining its full original
history in addition to the independent new cut6 witnesses. -/
theorem caps_phase56_six_sixteen_twelve_ten_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    ∃ y t z v x : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile width rows base y t z v x a b c d e := by
  obtain ⟨B,old⟩ :=
    Terminal56SixSixteenTwelveTenSixtyFive.caps_phase56_six_sixteen_twelve_ten_sixty_five_profile
      width rows hc base hb h56 h16 h12 hTen
  have five : FiveProfile width rows base B := {
    history := old.high61
    later65 := old.later65
    width_seven := Nat.le_trans (by decide : 7≤8) old.width_eight
    bcut := old.bcut
    q61 := old.q61
    q62 := old.q62
    q63 := old.q63
    q64 := old.q64
    q65 := old.q65
    cut61_five := old.cut61_five
    cut63_five := old.cut63_five
    cut64_five := old.cut64_five
    cut65_four := old.cut65_four
    fifth65 := old.fifth65 }
  obtain ⟨y,t,z,v,x,a,b,c,d,e,p⟩ :=
    actual_sixth_profile width rows hc base hb B five
  exact ⟨y,t,z,v,x,a,b,c,d,e,{
    sixth := p
    original := ⟨B,old⟩ }⟩

theorem caps_phase56_six_sixteen_twelve_ten_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    (rows.getD (base+61) []).getD 5 0∈[11,15,16] := by
  obtain ⟨y,t,z,v,x,a,b,c,d,e,p⟩ :=
    caps_phase56_six_sixteen_twelve_ten_sixth_profile width rows hc base hb h56 h16 h12 hTen
  simpa only [p.sixth.yval] using source_values _ _ _ _ _ _ _ p.sixth.selected

theorem caps_phase56_six_sixteen_twelve_ten_sixth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    SixthPort ((rows.getD (base+61) []).getD 5 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6)
      (highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6)
      ((rows.getD (base+63) []).getD 5 0)
      ((rows.getD (base+64) []).getD 5 0)
      ((rows.getD (base+65) []).getD 4 0) := by
  obtain ⟨y,t,z,v,x,a,b,c,d,e,p⟩ :=
    caps_phase56_six_sixteen_twelve_ten_sixth_profile width rows hc base hb h56 h16 h12 hTen
  simpa only [p.sixth.yval,p.sixth.acut,p.sixth.ccut,p.sixth.dcut,p.sixth.zval,p.sixth.vval,p.sixth.xval] using p.sixth.selected

/-- The same moving60 edge uses a fresh actual cut7 and its fixed old cut6. -/
theorem caps_phase60_sixth_high_next_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (entry : (rows.getD (base+60) []).take 6=[11,14,10,7,18,9])
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1) :
    (rows.getD (base+61) []).getD 5 0≤9 := by
  obtain ⟨s,sval,q60⟩ := actual_extend width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ entry
  change (rows.getD (base+60) []).take 7=[11,14,10,7,18,9,s.val] at q60
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  change (rows.getD (base+61) []).take 6=
    (step 60 ((rows.getD (base+60) []).take 7) k.val).take 6 at out60
  rw [q60] at out60
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 6 hw7 _ q60 k kcut
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=
    (s.val+k.val)/10 at rec60
  have gate : (s.val+k.val)/10=1 := rec60.symm.trans cut60
  have coordinate :
      ((step 60 [11,14,10,7,18,9,s.val] k.val).take 6).getD 5 0=
        (s.val+1)%10 := by
    simpa only [gate] using (coordinate60 s.val k.val)
  have observed := take_value _ _ 6 5 (by decide) out60
  have image := observed.trans coordinate
  rw [image]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))

/-- Reusable obstruction at the SAME60/61 rows. The retained High61 history
supplies the width and the accepted65 port; no original12 entry is assumed. -/
theorem caps_phase60_sixth_high_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,18,9])
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k) : False := by
  obtain ⟨B,five⟩ := actual_five_profile width rows hc base hb q61 cut61 history
  obtain ⟨y,t,z,v,x,a,b,c,d,e,p⟩ := actual_sixth_profile width rows hc base hb B five
  have upper := caps_phase60_sixth_high_next_upper width rows hc base hb
    five.width_seven q60 cut60
  have values := source_values y a c d z v x p.selected
  rw [p.yval] at values
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

/-- Only the two independent actual56cut7/58cut6 inlets remain free. -/
theorem row60_ten (b d : Fin 2) :
    Terminal56SixSixteenTwelveHigh61.row60 2 1 b 1 d 1=
      [11,14,10,7,18,9] := by
  have hb : b=0 ∨ b=1 := by
    have h : b.val=0 ∨ b.val=1 := by omega
    rcases h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hd : d=0 ∨ d=1 := by
    have h : d.val=0 ∨ d.val=1 := by omega
    rcases h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> rfl

/-- Conditional original12/source53sixth10 closure through the reusable
SAME60/61 obstruction. The full original history is retained up to its use. -/
theorem caps_phase56_six_sixteen_twelve_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) : False := by
  obtain ⟨oldB,p⟩ :=
    Terminal56SixSixteenTwelveTenSixtyFive.caps_phase56_six_sixteen_twelve_ten_sixty_five_profile
      width rows hc base hb h56 h16 h12 hTen
  obtain ⟨i,C,incoming⟩ := p.prior.incoming
  obtain ⟨z55,A55,B56,C57,D58,E59,F60,K61,future⟩ := incoming.prior.future
  have z55eq : z55=(2 : Fin 19) := Fin.ext (future.zval.trans p.prior.seventh55)
  have A55eq : A55=(1 : Fin 2) := Fin.ext (future.acut.trans p.prior.cut55_seven)
  have C57eq : C57=(1 : Fin 2) := Fin.ext (future.ccut.trans p.prior.cut57_six)
  have E59eq : E59=(1 : Fin 2) := Fin.ext (future.ecut.trans p.prior.cut59_six)
  have q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,18,9] := by
    calc
      _=Terminal56SixSixteenTwelveHigh61.row60 z55 A55 B56 C57 D58 E59 := future.q60
      _=Terminal56SixSixteenTwelveHigh61.row60 2 1 B56 1 D58 1 := by
        rw [z55eq,A55eq,C57eq,E59eq]
      _=[11,14,10,7,18,9] := row60_ten B56 D58
  exact caps_phase60_sixth_high_nine_excluded width rows hc base hb
    q60 p.prior.cut60_six p.q61 p.cut61_five p.high61

/-- Reusable SAME61 inverse. Its full retained 61/65 histories are unchanged. -/
theorem caps_phase61_eight_sixteen_nine_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k) :
    ∃ y t z v x : Fin 19, ∃ a b c d e : Fin 2,
      SixthProfile width rows base y t z v x a b c d e := by
  obtain ⟨B,five⟩ := actual_five_profile width rows hc base hb q61 cut61 history
  exact actual_sixth_profile width rows hc base hb B five

theorem caps_phase61_eight_sixteen_nine_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1)
    (history : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k) :
    (rows.getD (base+61) []).getD 5 0∈[11,15,16] := by
  obtain ⟨y,t,z,v,x,a,b,c,d,e,p⟩ :=
    caps_phase61_eight_sixteen_nine_sixth_profile width rows hc base hb q61 cut61 history
  simpa only [p.yval] using source_values y a c d z v x p.selected

#print axioms caps_phase56_six_sixteen_twelve_ten_sixth_profile
#print axioms caps_phase56_six_sixteen_twelve_ten_sixth_values
#print axioms caps_phase56_six_sixteen_twelve_ten_sixth_ports
#print axioms caps_phase60_sixth_high_next_upper
#print axioms caps_phase60_sixth_high_nine_excluded
#print axioms row60_ten
#print axioms caps_phase56_six_sixteen_twelve_ten_excluded
#print axioms caps_phase61_eight_sixteen_nine_sixth_profile
#print axioms caps_phase61_eight_sixteen_nine_sixth_values
end W20ScalarT240.Terminal56SixSixteenTwelveTenSixth
