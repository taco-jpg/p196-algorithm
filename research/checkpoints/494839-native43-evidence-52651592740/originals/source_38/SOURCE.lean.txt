import Lean
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSixthAlgebra
import P196.W20ScalarT240.Terminal61FourteenEightFourClosedActual
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196TwoSixthGetDBound" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedActual
    `W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed.getD_bound)
private abbrev getD_bound := p196TwoSixthGetDBound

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

private theorem selected_fifth_bounds (z : Nat)
    (selected : z∈[1,2,3,4,6,7,8,9]) : z≤9 ∧ z≠5 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

structure SixthProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2) (u r s t : Fin 19) (D A B C : Fin 2) : Prop where
  prior : Terminal61FourteenEightSixtyFive.ActualProfile
    width rows base w x a b c d k u D
  rval : r.val=(rows.getD (base+61) []).getD 5 0
  sval : s.val=(rows.getD (base+62) []).getD 5 0
  tval : t.val=(rows.getD (base+63) []).getD 5 0
  Acut : A.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6
  Bcut : B.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 6
  Ccut : C.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6
  q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,8,r.val]
  q62 : (rows.getD (base+62) []).take 6=[15,12,17,8,17,s.val]
  q63 : (rows.getD (base+63) []).take 6=[7,9,11,16,16,t.val]
  image61 : (rows.getD (base+62) []).take 6=
    (step 61 [7,6,8,14,8,r.val] A.val).take 6
  image62 : (rows.getD (base+63) []).take 6=
    (step 62 [15,12,17,8,17,s.val] B.val).take 6
  image63 : (rows.getD (base+64) []).take 6=
    (step 63 [7,9,11,16,16,t.val] C.val).take 6
  cut61 : (r.val+A.val)/10=0
  cut63 : (t.val+C.val)/10=1
  sixth62 : s.val=r.val%10+(r.val+A.val)%10
  sixth63 : t.val=(s.val+1)%10+(17+(s.val+B.val)/10)%10
  sixth64 : u.val=(t.val+1)%10+(t.val+C.val)%10
  lower61 : 1≤r.val
  upper61 : r.val≤8

theorem profile_sixth61_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (prior : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D) :
    ∃ r s t : Fin 19, ∃ A B C : Fin 2,
      SixthProfile width rows base w x a b c d k u r s t D A B C := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) prior.prior.width_seven
  have ew : w=(14 : Fin 19) := Fin.ext prior.source_fourteen
  have ex : x=(8 : Fin 19) := Fin.ext prior.source_eight
  have literals := Terminal56SixSixteenSixteenTwoFuture.eight_rows a b c d
  have q61five : (rows.getD (base+61) []).take 5=[7,6,8,14,8] := by
    simpa only [ew,ex] using prior.prior.q61
  have q62five : (rows.getD (base+62) []).take 5=[15,12,17,8,17] := by
    simpa only [ew,ex,literals.1,prior.a_zero,Nat.add_zero] using prior.prior.q62
  have q63five : (rows.getD (base+63) []).take 5=[7,9,11,16,16] := by
    simpa only [ew,ex,literals.2.1,prior.a_zero,Nat.add_zero] using prior.prior.q63
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc (base+62) (phase_lt base 62 hb (by decide)))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (phase_lt base 63 hb (by decide)))
  let r : Fin 19 := ⟨(rows.getD (base+61) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports61.2.2.1)⟩
  let s : Fin 19 := ⟨(rows.getD (base+62) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports62.2.2.1)⟩
  let t : Fin 19 := ⟨(rows.getD (base+63) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports63.2.2.1)⟩
  have index61 : 5<(rows.getD (base+61) []).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have index62 : 5<(rows.getD (base+62) []).length := by
    rw [ports62.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have index63 : 5<(rows.getD (base+63) []).length := by
    rw [ports63.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,8,r.val] := by
    calc
      _=(rows.getD (base+61) []).take 5 ++ [r.val] := take_succ_getD _ 5 index61
      _=[7,6,8,14,8,r.val] := congrArg (fun row : List Nat => row ++ [r.val]) q61five
  have q62 : (rows.getD (base+62) []).take 6=[15,12,17,8,17,s.val] := by
    calc
      _=(rows.getD (base+62) []).take 5 ++ [s.val] := take_succ_getD _ 5 index62
      _=[15,12,17,8,17,s.val] := congrArg (fun row : List Nat => row ++ [s.val]) q62five
  have q63 : (rows.getD (base+63) []).take 6=[7,9,11,16,16,t.val] := by
    calc
      _=(rows.getD (base+63) []).take 5 ++ [t.val] := take_succ_getD _ 5 index63
      _=[7,9,11,16,16,t.val] := congrArg (fun row : List Nat => row ++ [t.val]) q63five
  obtain ⟨A,Acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨B,Bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  obtain ⟨C,Ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have image61 : (rows.getD (base+62) []).take 6=
      (step 61 [7,6,8,14,8,r.val] A.val).take 6 := by
    simpa only [forwardPrefix,q61] using out61
  have image62 : (rows.getD (base+63) []).take 6=
      (step 62 [15,12,17,8,17,s.val] B.val).take 6 := by
    simpa only [forwardPrefix,q62] using out62
  have image63 : (rows.getD (base+64) []).take 6=
      (step 63 [7,9,11,16,16,t.val] C.val).take 6 := by
    simpa only [forwardPrefix,q63] using out63
  have imageS : s.val=r.val%10+(r.val+A.val)%10 :=
    (take_value _ _ 6 5 (by decide) image61).trans (sixth62_image r.val A.val)
  have imageT : t.val=(s.val+1)%10+(17+(s.val+B.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image62).trans (sixth63_image s.val B.val)
  have imageU : u.val=(t.val+1)%10+(t.val+C.val)%10 :=
    prior.uval.trans
      ((take_value _ _ 6 5 (by decide) image63).trans (sixth64_image t.val C.val))
  have rec61 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 5 hw6 _ q61 A Acut
  have rec63 := actual_cut width rows hc (base+63)
    (phase_lt base 63 hb (by decide)) 5 hw6 _ q63 C Ccut
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=
    (r.val+A.val)/10 at rec61
  change highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=
    (t.val+C.val)/10 at rec63
  have cut61 : (r.val+A.val)/10=0 :=
    rec61.symm.trans (prior.prior.acut.symm.trans prior.a_zero)
  have cut63 : (t.val+C.val)/10=1 :=
    rec63.symm.trans (prior.prior.ccut.symm.trans prior.c_one)
  obtain ⟨v,I,J,K,L,later⟩ := prior.later
  have selected65 : (rows.getD (base+65) []).getD 4 0∈[1,2,3,4,6,7,8,9] := by
    simpa only [later.wval] using later.selected
  have future : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+(u.val+D.val)/10 := by
    simpa only [prior.cut64] using prior.fifth65
  have selectedBounds := selected_fifth_bounds
    ((rows.getD (base+65) []).getD 4 0) selected65
  have upper65 : (rows.getD (base+65) []).getD 4 0≤9 := selectedBounds.1
  have notFive : (rows.getD (base+65) []).getD 4 0≠5 := selectedBounds.2
  have bounds := sixth61_bounds r.val A.val s.val B.val t.val C.val u.val D.val
    ((rows.getD (base+65) []).getD 4 0)
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    cut61 imageS imageT cut63 imageU future upper65 notFive
  exact ⟨r,s,t,A,B,C,{
    prior := prior
    rval := rfl
    sval := rfl
    tval := rfl
    Acut := Acut
    Bcut := Bcut
    Ccut := Ccut
    q61 := q61
    q62 := q62
    q63 := q63
    image61 := image61
    image62 := image62
    image63 := image63
    cut61 := cut61
    cut63 := cut63
    sixth62 := imageS
    sixth63 := imageT
    sixth64 := imageU
    lower61 := bounds.1
    upper61 := bounds.2 }⟩

structure LateProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (r t l m n s : Fin 19) (a b c d e f : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenTwoEighth.LateProfile
    width rows base r t l m n a b c d e
  source_ten : r.val=10
  sval : s.val=(rows.getD (base+60) []).getD 6 0
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7
  q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,s.val]
  image59 : (rows.getD (base+60) []).take 7=
    (step 59 [15,16,14,13,7,15,n.val] e.val).take 7
  image60 : (rows.getD (base+61) []).take 6=
    (step 60 [11,14,10,7,16,10,s.val] f.val).take 6
  seventh60 : s.val=(n.val+1)%10+(n.val+e.val)%10
  sixth61 : (rows.getD (base+61) []).getD 5 0=
    (s.val+1)%10+(10+(s.val+f.val)/10)%10
  selected : TailPorts a.val c.val e.val f.val
    ((rows.getD (base+61) []).getD 5 0)

theorem profile_late
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (r t l m n : Fin 19) (a b c d e : Fin 2)
    (prior : Terminal56SixSixteenSixteenTwoEighth.LateProfile
      width rows base r t l m n a b c d e)
    (rTen : r.val=10)
    (q60six : (rows.getD (base+60) []).take 6=[11,14,10,7,16,10])
    (lower61 : 1≤(rows.getD (base+61) []).getD 5 0)
    (upper61 : (rows.getD (base+61) []).getD 5 0≤8) :
    ∃ s : Fin 19, ∃ f : Fin 2,
      LateProfile width rows base r t l m n s a b c d e f := by
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide)))
  let s : Fin 19 := ⟨(rows.getD (base+60) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports60.2.2.1)⟩
  have index60 : 6<(rows.getD (base+60) []).length := by
    rw [ports60.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7
  have q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,s.val] := by
    calc
      _=(rows.getD (base+60) []).take 6 ++ [s.val] := take_succ_getD _ 6 index60
      _=[11,14,10,7,16,10,s.val] :=
        congrArg (fun row : List Nat => row ++ [s.val]) q60six
  obtain ⟨eta,etacut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw7 7 (by decide)
  have sameEta : eta.val=e.val := etacut.trans prior.ecut.symm
  have image59 : (rows.getD (base+60) []).take 7=
      (step 59 [15,16,14,13,7,15,n.val] e.val).take 7 := by
    simpa only [forwardPrefix,prior.q59,sameEta] using out59
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have image60 : (rows.getD (base+61) []).take 6=
      (step 60 [11,14,10,7,16,10,s.val] f.val).take 6 := by
    simpa only [forwardPrefix,q60] using out60
  have value60 : s.val=(n.val+1)%10+(n.val+e.val)%10 :=
    (take_value _ _ 7 6 (by decide) image59).trans (seventh60_image n.val e.val)
  have value61 : (rows.getD (base+61) []).getD 5 0=
      (s.val+1)%10+(10+(s.val+f.val)/10)%10 :=
    (take_value _ _ 6 5 (by decide) image60).trans (sixth61_image s.val f.val)
  have image56 : t.val=10%10+(10+a.val)%10 := by
    simpa only [rTen] using prior.image56
  have picked := tail_ports a.val b.val c.val d.val e.val f.val
    t.val l.val m.val n.val s.val ((rows.getD (base+61) []).getD 5 0)
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
    (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ f.isLt)
    image56 prior.image57 prior.image58 prior.image59 prior.cut59
    value60 value61 lower61 upper61
  exact ⟨s,f,{
    prior := prior
    source_ten := rTen
    sval := rfl
    fcut := fcut
    q60 := q60
    image59 := image59
    image60 := image60
    seventh60 := value60
    sixth61 := value61
    selected := picked }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  future : Terminal61FourteenEightFourClosed.OriginalProfile width rows base
  incoming : Terminal56SixSixteenSixteenTwoTwelveClosed.ActualProfile width rows base
  sixth : ∃ (w x : Fin 19) (a b c d k : Fin 2)
      (u r s t : Fin 19) (D A B C : Fin 2),
    SixthProfile width rows base w x a b c d k u r s t D A B C
  late : ∃ (r t l m n s : Fin 19) (a b c d e f : Fin 2),
    LateProfile width rows base r t l m n s a b c d e f
  cut57_seven : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0
  sixth61 : (rows.getD (base+61) []).getD 5 0∈[1,7,8]

theorem caps_phase56_six_sixteen_sixteen_two_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  have future :=
    Terminal61FourteenEightFourClosed.caps_phase56_six_sixteen_sixteen_two_four_closed_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  have incoming :=
    Terminal56SixSixteenSixteenTwoTwelveClosed.caps_phase56_six_sixteen_sixteen_two_twelve_closed_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,x,a,b,c,d,k,u,D,p⟩ := future.prior.future
  obtain ⟨r,s,t,A,B,C,sixth⟩ := profile_sixth61_bounds
    width rows hc base hb w x a b c d k u D p
  have lower61 : 1≤(rows.getD (base+61) []).getD 5 0 := by
    simpa only [sixth.rval] using sixth.lower61
  have upper61 : (rows.getD (base+61) []).getD 5 0≤8 := by
    simpa only [sixth.rval] using sixth.upper61
  obtain ⟨j,x0,y0,u0,t0,p0,s0,k0,r0,T0,l0,m0,n0,z0,R0,
    a0,b0,c0,A0,B0,C0,D0,E0,F0,G0,H0,aa,bb,cc,dd,ee,mu,nu,old⟩ := incoming.prior
  have zTen : z0.val=10 :=
    old.earlier.zval.trans (take_value _ _ 8 7 (by decide) incoming.q53)
  have Rzero : R0.val=0 := by
    rcases old.eighth with left | right
    · exact left.2.2
    · have impossible : (10 : Nat)=12 := zTen.symm.trans right.1
      exact False.elim ((by decide : (10 : Nat)≠12) impossible)
  have rTen : r0.val=10 := by
    rcases old.earlier.source54 with left | right
    · exact left.1
    · have impossible : (0 : Nat)=5 := Rzero.symm.trans right.2
      exact False.elim ((by decide : (0 : Nat)≠5) impossible)
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤9) incoming.width_nine
  obtain ⟨S,f,late⟩ := profile_late width rows hc base hb hw7
    r0 T0 l0 m0 n0 aa bb cc dd ee old.later rTen
    old.prior.q60 lower61 upper61
  have picked := tail_values aa.val cc.val ee.val f.val
    ((rows.getD (base+61) []).getD 5 0) (Nat.le_of_lt_succ ee.isLt) late.selected
  exact {
    future := future
    incoming := incoming
    sixth := ⟨w,x,a,b,c,d,k,u,r,s,t,D,A,B,C,sixth⟩
    late := ⟨r0,T0,l0,m0,n0,S,aa,bb,cc,dd,ee,f,late⟩
    cut57_seven := old.later.ccut.symm.trans picked.1
    sixth61 := picked.2 }

theorem caps_phase56_six_sixteen_sixteen_two_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 ∧
      (rows.getD (base+61) []).getD 5 0∈[1,7,8] ∧
      (rows.getD (base+65) []).getD 4 0∈[6,7,8,9] := by
  have p := caps_phase56_six_sixteen_sixteen_two_sixth_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  exact ⟨p.cut57_seven,p.sixth61,p.future.fifth65⟩

#print axioms profile_sixth61_bounds
#print axioms profile_late
#print axioms caps_phase56_six_sixteen_sixteen_two_sixth_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_sixth_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSixth
