import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoJointAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoNineClosed

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoJoint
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

theorem caps_one_high_corner_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,9])
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1)
    (q61 : (rows.getD (base+61) []).take 6=[7,6,8,14,8,1])
    (cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1)
    (cut63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0) :
    False := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  have index60 : 7<(rows.getD (base+60) []).length := by rw [ports60.1]; omega
  let p := (rows.getD (base+60) []).getD 7 0
  have wide60 : (rows.getD (base+60) []).take 8=[11,14,10,7,16,10,9,p] := by
    calc
      _=(rows.getD (base+60) []).take 7 ++ [p] := take_succ_getD _ 7 index60
      _=[11,14,10,7,16,10,9,p] := congrArg (fun q : List Nat => q ++ [p]) q60
  obtain ⟨f,fcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 8 (by decide) hw8 7 (by decide)
  have image60 : (rows.getD (base+61) []).take 7=
      (step 60 [11,14,10,7,16,10,9,p] f.val).take 7 := by
    simpa only [forwardPrefix,wide60] using out60
  have rec60 := actual_cut width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) 7 hw8 _ wide60 f fcut
  have quotient60 : (p+f.val)/10=1 := rec60.symm.trans cut60
  have seventh61 : (rows.getD (base+61) []).getD 6 0=
      (p+1)%10+(9+(p+f.val)/10)%10 :=
    (take_value _ _ 7 6 (by decide) image60).trans (seventh61_from60 p f.val)
  have upper61 : (rows.getD (base+61) []).getD 6 0≤9 := by
    rw [quotient60] at seventh61
    have bound : (p+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
    omega
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have index61 : 6<(rows.getD (base+61) []).length := by rw [ports61.1]; omega
  have rec61 := highCarryAt_eq (rows.getD (base+61) [])
    (scalarCarry (base+61)) 6 index61
  change highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=
    ((rows.getD (base+61) []).getD 6 0+
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7)/10 at rec61
  rw [cut61] at rec61
  have bit61 := ports61.2.2.2.2.1 7
  have value61 : (rows.getD (base+61) []).getD 6 0=9 := by omega
  have next61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 7=1 := by omega
  have wide61 : (rows.getD (base+61) []).take 7=[7,6,8,14,8,1,9] := by
    simpa only [q61,value61] using take_succ_getD (rows.getD (base+61) []) 6 index61
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 7 (by decide) hw7 7 (by decide)
  have aone : a.val=1 := acut.trans next61
  have image61 : (rows.getD (base+62) []).take 7=
      (step 61 [7,6,8,14,8,1,9] 1).take 7 := by
    simpa only [forwardPrefix,wide61,aone] using out61
  have wide62 : (rows.getD (base+62) []).take 7=[15,12,17,8,17,3,9] :=
    image61.trans one_high_row62
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 7 (by decide) hw7 7 (by decide)
  have image62 : (rows.getD (base+63) []).take 7=
      (step 62 [15,12,17,8,17,3,9] b.val).take 7 := by
    simpa only [forwardPrefix,wide62] using out62
  have value63 : (rows.getD (base+63) []).getD 6 0=12+b.val :=
    (take_value _ _ 7 6 (by decide) image62).trans (one_high_seventh63 b)
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  have index63 : 6<(rows.getD (base+63) []).length := by rw [ports63.1]; omega
  have rec63 := highCarryAt_eq (rows.getD (base+63) [])
    (scalarCarry (base+63)) 6 index63
  rw [cut63,value63] at rec63
  omega

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenSixteenTwoNineClosed.OriginalProfile width rows base
  joint : Joint
    ((rows.getD (base+61) []).getD 5 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6)
    (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6)
    ((rows.getD (base+65) []).getD 4 0)
  cut61_iff : (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1 ↔
    (rows.getD (base+61) []).getD 5 0=7)

theorem caps_phase56_six_sixteen_sixteen_two_joint_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    OriginalProfile width rows base := by
  have prior :=
    Terminal56SixSixteenSixteenTwoNineClosed.caps_phase56_six_sixteen_sixteen_two_nine_closed_profile
      width rows hc base hb h56 h16 hSixteen hTwo
  obtain ⟨w,x,a,b,c,d,k,u,r,s,t,D,A,B,C,p⟩ := prior.prior.sixth
  have choices65 := prior.fifth65
  have lower65 : 6≤(rows.getD (base+65) []).getD 4 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices65
    omega
  have upper65 : (rows.getD (base+65) []).getD 4 0≤8 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices65
    omega
  have future : (rows.getD (base+65) []).getD 4 0=
      (u.val+1)%10+4+(u.val+D.val)/10 := by
    simpa only [p.prior.cut64] using p.prior.fifth65
  have oneLow : r.val=1 → A.val=0 := by
    intro rone
    by_cases azero : A.val=0
    · exact azero
    · have abit := A.isLt
      have aone : A.val=1 := by omega
      have source62 : s.val=1%10+(1+A.val)%10 := by
        simpa only [rone] using p.sixth62
      have value65 := one_tail_value A.val B.val C.val D.val
        s.val t.val u.val ((rows.getD (base+65) []).getD 4 0)
        (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
        (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
        source62 p.sixth63 p.sixth64 future
      have czero : C.val=0 := by omega
      have actualOne : (rows.getD (base+61) []).getD 5 0=1 := p.rval.symm.trans rone
      obtain ⟨r0,t0,l0,m0,n0,s0,a0,b0,c0,d0,e0,f0,late⟩ := prior.prior.late
      have selectedOne : Terminal56SixSixteenSixteenTwoSixth.TailPorts
          a0.val c0.val e0.val f0.val 1 := by
        simpa only [actualOne] using late.selected
      have lowerN : 5≤n0.val := by
        have image := late.prior.image59
        omega
      have imageOne : 1=(s0.val+1)%10+(10+(s0.val+f0.val)/10)%10 := by
        simpa only [actualOne] using late.sixth61
      obtain ⟨source60,high60⟩ := one_late_source
        a0.val c0.val e0.val f0.val n0.val s0.val selectedOne
        lowerN late.prior.cut59 late.seventh60 imageOne
      have q60seven : (rows.getD (base+60) []).take 7=[11,14,10,7,16,10,9] := by
        simpa only [source60] using late.q60
      have cut60seven : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 7=1 :=
        late.fcut.symm.trans high60
      have q61six : (rows.getD (base+61) []).take 6=[7,6,8,14,8,1] := by
        simpa only [rone] using p.q61
      have cut61six : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1 :=
        p.Acut.symm.trans aone
      have cut63six : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0 :=
        p.Ccut.symm.trans czero
      have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) prior.prior.incoming.width_nine
      exact False.elim (caps_one_high_corner_excluded width rows hc base hb hw8
        q60seven cut60seven q61six cut61six cut63six)
  have sourceValues : r.val∈[1,7,8] := by
    simpa only [p.rval] using prior.prior.sixth61
  have picked := select_joint r.val A.val B.val C.val D.val s.val t.val u.val
    ((rows.getD (base+65) []).getD 4 0) sourceValues
    (Nat.le_of_lt_succ A.isLt) (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) (Nat.le_of_lt_succ D.isLt)
    p.sixth62 p.sixth63 p.sixth64 future lower65 upper65 oneLow
  have actualJoint : Joint
      ((rows.getD (base+61) []).getD 5 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6)
      ((rows.getD (base+65) []).getD 4 0) := by
    simpa only [p.rval,p.Acut,p.Ccut] using picked
  exact {
    prior := prior
    joint := actualJoint
    cut61_iff := joint_cut61 _ _ _ _ actualJoint }

theorem caps_phase56_six_sixteen_sixteen_two_joint_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) :
    Joint ((rows.getD (base+61) []).getD 5 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6)
      ((rows.getD (base+65) []).getD 4 0) ∧
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 6=1 ↔
        (rows.getD (base+61) []).getD 5 0=7) := by
  have p := caps_phase56_six_sixteen_sixteen_two_joint_profile
    width rows hc base hb h56 h16 hSixteen hTwo
  exact ⟨p.joint,p.cut61_iff⟩

#print axioms caps_one_high_corner_excluded
#print axioms caps_phase56_six_sixteen_sixteen_two_joint_profile
#print axioms caps_phase56_six_sixteen_sixteen_two_joint_values
end W20ScalarT240.Terminal56SixSixteenSixteenTwoJoint
