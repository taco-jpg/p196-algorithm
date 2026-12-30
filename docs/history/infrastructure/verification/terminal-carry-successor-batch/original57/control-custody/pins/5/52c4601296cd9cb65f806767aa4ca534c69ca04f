import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFutureAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenEightHighActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFuture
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem caps_seventh61_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,16]) :
    6≤(rows.getD (base+61) []).getD 6 0 := by
  have ports := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have index : 7<(rows.getD (base+60) []).length := by rw [ports.1]; omega
  let p := (rows.getD (base+60) []).getD 7 0
  have wide : (rows.getD (base+60) []).take 8=[11,14,10,7,16,10,16,p] := by
    calc
      _=(rows.getD (base+60) []).take 7 ++ [p] := take_succ_getD _ 7 index
      _=[11,14,10,7,16,10,16,p] := congrArg (fun q : List Nat => q ++ [p]) q60
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  have image60 : (rows.getD (base+61) []).take 7=
      (step 60 [11,14,10,7,16,10,16,p] f.val).take 7 := by
    simpa only [forwardPrefix,wide] using out60
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 7 hw8 _ wide f fcut
  have bound := ports.2.2.2.2.1 7
  have quotient : (p+f.val)/10≤1 := by
    change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=
      (p+f.val)/10 at rec60
    omega
  have delayed : (16+(p+f.val)/10)%10=6+(p+f.val)/10 := by omega
  have value := (take_value _ _ 7 6 (by decide) image60).trans
    (seventh61_image p f.val)
  rw [delayed] at value
  omega

structure ColumnProfile (rows : List (List Nat)) (base : Nat)
    (k u v w z : Fin 19) (a b c d e : Fin 2) : Prop where
  kval : k.val=(rows.getD (base+61) []).getD 6 0
  uval : u.val=(rows.getD (base+62) []).getD 6 0
  vval : v.val=(rows.getD (base+63) []).getD 6 0
  wval : w.val=(rows.getD (base+64) []).getD 6 0
  zval : z.val=(rows.getD (base+65) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 7
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 7
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 7
  ecut : e.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6
  q61 : (rows.getD (base+61) []).take 7=[7,6,8,14,8,8,k.val]
  q62 : (rows.getD (base+62) []).take 7=[15,12,17,8,17,16,u.val]
  q63 : (rows.getD (base+63) []).take 7=[7,9,11,16,16,15,v.val]
  q64 : (rows.getD (base+64) []).take 7=[15,9,3,14,14,12,w.val]
  q65 : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z.val]
  image61 : (rows.getD (base+62) []).take 7=
    (step 61 [7,6,8,14,8,8,k.val] a.val).take 7
  image62 : (rows.getD (base+63) []).take 7=
    (step 62 [15,12,17,8,17,16,u.val] b.val).take 7
  image63 : (rows.getD (base+64) []).take 7=
    (step 63 [7,9,11,16,16,15,v.val] c.val).take 7
  image64 : (rows.getD (base+65) []).take 6=
    (step 64 [15,9,3,14,14,12,w.val] d.val).take 6
  first : (k.val+a.val)/10=0
  second : (u.val+b.val)/10=1
  third : (v.val+c.val)/10=1
  fourth : (w.val+d.val)/10=0
  last : (z.val+e.val)/10=1
  cut62_six : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=1
  cut63_six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1
  cut64_six : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0
  selected : Port k.val a.val c.val e.val z.val
  source62 : u.val=14+a.val
  source63 : v.val=12+a.val

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoJoint.OriginalProfile width rows base
  future65 : Terminal65ThirteenEightTenEightHigh.ActualProfile rows base
  column : ∃ k u v w z : Fin 19, ∃ a b c d e : Fin 2,
    ColumnProfile rows base k u v w z a b c d e
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,16]
  seventh61 : (rows.getD (base+61) []).getD 6 0=7
  cut62_six : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=1
  cut63_six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1
  cut64_six : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0
  sixth65 : (rows.getD (base+65) []).getD 5 0∈[9,10,11]


theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (w0 x0 : Fin 19) (a0 b0 c0 d0 j0 : Fin 2)
    (u0 r0 s0 t0 : Fin 19) (D0 A0 B0 C0 : Fin 2)
    (p : Terminal56SixSixteenSixteenTwoSixth.SixthProfile
      width rows base w0 x0 a0 b0 c0 d0 j0 u0 r0 s0 t0 D0 A0 B0 C0)
    (rEight : r0.val=8) (AZero : A0.val=0)
    (lower : 6≤(rows.getD (base+61) []).getD 6 0) :
    ∃ k u v w z : Fin 19, ∃ a b c d e : Fin 2,
      ColumnProfile rows base k u v w z a b c d e ∧
        Terminal65ThirteenEightTenEightHigh.ActualProfile rows base := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have sSixteen : s0.val=16 := by
    calc
      s0.val=8%10+(8+0)%10 := by simpa only [rEight,AZero] using p.sixth62
      _=16 := rfl
  have Bbound : B0.val≤1 := Nat.le_of_lt_succ B0.isLt
  have qB : (16+B0.val)/10=1 := by omega
  have tFifteen : t0.val=15 := by
    calc
      t0.val=(16+1)%10+(17+(16+B0.val)/10)%10 := by
        simpa only [sSixteen] using p.sixth63
      _=15 := by rw [qB]
  have q61six : (rows.getD (base+61) []).take 6=[7,6,8,14,8,8] := by
    simpa only [rEight] using p.q61
  have q62six : (rows.getD (base+62) []).take 6=[15,12,17,8,17,16] := by
    simpa only [sSixteen] using p.q62
  have q63six : (rows.getD (base+63) []).take 6=[7,9,11,16,16,15] := by
    simpa only [tFifteen] using p.q63
  have old61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=0 :=
    p.Acut.symm.trans AZero
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc _ (phase_lt base 62 hb (by decide)))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc _ (phase_lt base 64 hb (by decide)))
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let k : Fin 19 := ⟨(rows.getD (base+61) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports61.2.2.1)⟩
  let u : Fin 19 := ⟨(rows.getD (base+62) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports62.2.2.1)⟩
  let v : Fin 19 := ⟨(rows.getD (base+63) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports63.2.2.1)⟩
  let w : Fin 19 := ⟨(rows.getD (base+64) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports64.2.2.1)⟩
  let z : Fin 19 := ⟨(rows.getD (base+65) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports65.2.2.1)⟩
  have index61 : 6<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have index62 : 6<(rows.getD (base+62) []).length := by rw [ports62.1]; omega
  have index63 : 6<(rows.getD (base+63) []).length := by rw [ports63.1]; omega
  have index64 : 6<(rows.getD (base+64) []).length := by rw [ports64.1]; omega
  have index65 : 5<(rows.getD (base+65) []).length := by rw [ports65.1]; omega
  have q61 : (rows.getD (base+61) []).take 7=[7,6,8,14,8,8,k.val] := by
    calc
      _=(rows.getD (base+61) []).take 6 ++ [k.val] := take_succ_getD _ 6 index61
      _=[7,6,8,14,8,8,k.val] := congrArg (fun row : List Nat => row ++ [k.val]) q61six
  have q62 : (rows.getD (base+62) []).take 7=[15,12,17,8,17,16,u.val] := by
    calc
      _=(rows.getD (base+62) []).take 6 ++ [u.val] := take_succ_getD _ 6 index62
      _=[15,12,17,8,17,16,u.val] := congrArg (fun row : List Nat => row ++ [u.val]) q62six
  have q63 : (rows.getD (base+63) []).take 7=[7,9,11,16,16,15,v.val] := by
    calc
      _=(rows.getD (base+63) []).take 6 ++ [v.val] := take_succ_getD _ 6 index63
      _=[7,9,11,16,16,15,v.val] := congrArg (fun row : List Nat => row ++ [v.val]) q63six
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 7 (by decide) hw7 7 (by decide)
  have image61 : (rows.getD (base+62) []).take 7=
      (step 61 [7,6,8,14,8,8,k.val] a.val).take 7 := by
    simpa only [forwardPrefix,q61] using out61
  have image62 : (rows.getD (base+63) []).take 7=
      (step 62 [15,12,17,8,17,16,u.val] b.val).take 7 := by
    simpa only [forwardPrefix,q62] using out62
  have image63 : (rows.getD (base+64) []).take 7=
      (step 63 [7,9,11,16,16,15,v.val] c.val).take 7 := by
    simpa only [forwardPrefix,q63] using out63
  have im62 : u.val=k.val%10+(k.val+a.val)%10 :=
    (take_value _ _ 7 6 (by decide) image61).trans (seventh62_image k.val a.val)
  have im63 : v.val=(u.val+1)%10+(16+(u.val+b.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) image62).trans (seventh63_image u.val b.val)
  have im64 : w.val=(v.val+1)%10+(v.val+c.val)%10 :=
    (take_value _ _ 7 6 (by decide) image63).trans (seventh64_image v.val c.val)
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 6 hw7 _ q61 a acut
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=
    (k.val+a.val)/10 at rec61
  have first : (k.val+a.val)/10=0 := rec61.symm.trans old61
  have lowerK : 6≤k.val := lower
  have middle := middle_columns k.val a.val b.val u.val v.val
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) lowerK first im62 im63
  have second : (u.val+b.val)/10=1 := middle.2.1
  have cbound : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have third : (v.val+c.val)/10=1 := by
    have vlo := middle.2.2.2.1
    have vhi := middle.2.2.2.2
    omega
  have rec62 := actual_cut width rows hc (base+62)
    (phase_lt base 62 hb (by decide)) 6 hw7 _ q62 b bcut
  change highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=
    (u.val+b.val)/10 at rec62
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 6 hw7 _ q63 c ccut
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=
    (v.val+c.val)/10 at rec63
  have actual62 : highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=1 :=
    rec62.trans second
  have actual63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1 :=
    rec63.trans third
  have COne : C0.val=1 := p.Ccut.trans actual63
  have uTwelve : u0.val=12 := by
    calc
      u0.val=(15+1)%10+(15+1)%10 := by
        simpa only [tFifteen,COne] using p.sixth64
      _=12 := rfl
  have q64six : (rows.getD (base+64) []).take 6=[15,9,3,14,14,12] := by
    simpa only [uTwelve] using p.prior.q64
  have q64 : (rows.getD (base+64) []).take 7=[15,9,3,14,14,12,w.val] := by
    calc
      _=(rows.getD (base+64) []).take 6 ++ [w.val] := take_succ_getD _ 6 index64
      _=[15,9,3,14,14,12,w.val] := congrArg (fun row : List Nat => row ++ [w.val]) q64six
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 7 (by decide) hw7 6 (by decide)
  have image64 : (rows.getD (base+65) []).take 6=
      (step 64 [15,9,3,14,14,12,w.val] d.val).take 6 := by
    simpa only [forwardPrefix,q64] using out64
  have im65 : z.val=(w.val+1)%10+(12+(w.val+d.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image64).trans (sixth65_image w.val d.val)
  have Dbound : D0.val≤1 := Nat.le_of_lt_succ D0.isLt
  have dOne : d0.val=1 := by
    calc
      d0.val=(u0.val+D0.val)/10 := p.prior.cut64
      _=1 := by rw [uTwelve]; omega
  have fifth65 : (rows.getD (base+65) []).getD 4 0=8 := by
    calc
      _=(12+1)%10+4+1 := by simpa only [uTwelve,dOne] using p.prior.fifth65
      _=8 := rfl
  have q65five : (rows.getD (base+65) []).take 5=[5,13,8,10,8] := by
    calc
      _=(rows.getD (base+65) []).take 4 ++ [(rows.getD (base+65) []).getD 4 0] :=
        take_succ_getD _ 4 (Nat.lt_trans (by decide : 4<5) index65)
      _=[5,13,8,10] ++ [8] := by rw [p.prior.q65four,fifth65]
      _=[5,13,8,10,8] := rfl
  have future65 :=
    Terminal65ThirteenEightTenEightHigh.caps_phase65_thirteen_eight_ten_eight_profile
      width rows hc base hb q65five
  have q65 : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z.val] := by
    calc
      _=(rows.getD (base+65) []).take 5 ++ [z.val] := take_succ_getD _ 5 index65
      _=[5,13,8,10,8,z.val] := congrArg (fun row : List Nat => row ++ [z.val]) q65five
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 6,
    Nat.lt_succ_of_le (ports65.2.2.2.2.1 6)⟩
  have rec65 := actual_cut width rows hc (base+65)
    (phase_lt base 65 hb (by decide)) 5 hw6 _ q65 e rfl
  change highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 5=
    (z.val+e.val)/10 at rec65
  have last : (z.val+e.val)/10=1 := rec65.symm.trans future65.cut65_five
  have picked := select_seventh k.val a.val b.val c.val d.val e.val
    u.val v.val w.val z.val
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    (Nat.le_of_lt_succ e.isLt) lowerK first im62 im63 im64 im65 last
  have rec64 := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 6 hw7 _ q64 d dcut
  change highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=
    (w.val+d.val)/10 at rec64
  have actual64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0 :=
    rec64.trans picked.2.2.2.1
  exact ⟨k,u,v,w,z,a,b,c,d,e,{
    kval := rfl
    uval := rfl
    vval := rfl
    wval := rfl
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := rfl
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    image61 := image61
    image62 := image62
    image63 := image63
    image64 := image64
    first := first
    second := picked.2.1
    third := picked.2.2.1
    fourth := picked.2.2.2.1
    last := last
    cut62_six := actual62
    cut63_six := actual63
    cut64_six := actual64
    selected := picked.1
    source62 := picked.2.2.2.2.1
    source63 := picked.2.2.2.2.2 },future65⟩

theorem caps_phase56_six_sixteen_sixteen_two_eight_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hEight : (rows.getD (base+61) []).getD 5 0=8) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoJoint.caps_phase56_six_sixteen_sixteen_two_joint_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w0,x0,a0,b0,c0,d0,j0,u0,r0,s0,t0,D0,A0,B0,C0,p⟩ := prior.prior.prior.sixth
  have rEight : r0.val=8 := p.rval.trans hEight
  have AZero : A0.val=0 := by
    by_cases zero : A0.val=0
    · exact zero
    · have bit := A0.isLt
      have one : A0.val=1 := by omega
      have actualOne : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1 :=
        p.Acut.symm.trans one
      have seven := prior.cut61_iff.mp actualOne
      omega
  obtain ⟨rL,tL,lL,mL,nL,sL,aL,bL,cL,dL,eL,fL,late⟩ := prior.prior.prior.late
  have selectedEight : Terminal56SixSixteenSixteenTwoSixth.TailPorts
      aL.val cL.val eL.val fL.val 8 := by
    simpa only [hEight] using late.selected
  have lowerN : 5≤nL.val := by
    have image := late.prior.image59
    omega
  have imageEight : 8=(sL.val+1)%10+(10+(sL.val+fL.val)/10)%10 := by
    simpa only [hEight] using late.sixth61
  have source60 := eight_late_source aL.val cL.val eL.val fL.val nL.val sL.val
    selectedEight (Nat.le_of_lt_succ fL.isLt) lowerN
    late.prior.cut59 late.seventh60 imageEight
  have q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,16] := by
    simpa only [source60.1] using late.q60
  have hw8 : 8≤width :=
    Nat.le_trans (by decide : 8≤9) prior.prior.prior.incoming.width_nine
  have lower := caps_seventh61_lower width rows hc base hb hw8 q60
  obtain ⟨k,u,v,w,z,a,b,c,d,e,column,future65⟩ :=
    profile_columns width rows hc base hb hw8 w0 x0 a0 b0 c0 d0 j0
      u0 r0 s0 t0 D0 A0 B0 C0 p rEight AZero lower
  have values65 : z.val∈[9,10,11] := by
    have picked := column.selected.2
    have bit := c.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases picked with left | right <;> omega
  exact {
    prior := prior
    future65 := future65
    column := ⟨k,u,v,w,z,a,b,c,d,e,column⟩
    q60 := q60
    seventh61 := column.kval.symm.trans column.selected.1
    cut62_six := column.cut62_six
    cut63_six := column.cut63_six
    cut64_six := column.cut64_six
    sixth65 := by simpa only [column.zval] using values65 }

theorem caps_phase56_six_sixteen_sixteen_two_eight_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2)
    (hEight : (rows.getD (base+61) []).getD 5 0=8) :
    (rows.getD (base+61) []).getD 6 0=7 ∧
      highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6=1 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=1 ∧
      highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 6=0 ∧
      (rows.getD (base+65) []).getD 5 0∈[9,10,11] := by
  have p := caps_phase56_six_sixteen_sixteen_two_eight_future_profile
    width rows hc base hb h56 h16 hSixteen hTwo hEight
  exact ⟨p.seventh61,p.cut62_six,p.cut63_six,p.cut64_six,p.sixth65⟩

#print axioms profile_columns
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_future_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_eight_future_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFuture
