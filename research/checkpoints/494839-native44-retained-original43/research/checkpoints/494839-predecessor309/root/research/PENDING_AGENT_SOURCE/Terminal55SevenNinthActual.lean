import P196.W20ScalarT240.Terminal55SevenNinthAlgebra
import P196.W20ScalarT240.Terminal55SevenNineWidthNine

namespace W20ScalarT240.Terminal55SevenNinth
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

private theorem seed_values (m y v h : Nat)
    (p : Terminal55SevenSixth.SourceSeed m y v h) :
    (m=9 ∨ m=14) ∧ (y=11 ∨ y=13) ∧ (v=3 ∨ v=7) := by
  have hm : m=9 ∨ m=14 := by
    rcases p.1 with ⟨hm,_⟩ | ⟨hm,_⟩
    · exact Or.inl hm
    · exact Or.inr hm
  rcases p.2 with ⟨hy,hv⟩ | ⟨hy,hv⟩
  · exact ⟨hm,Or.inl hy,Or.inl hv⟩
  · exact ⟨hm,Or.inr hy,Or.inr hv⟩

private theorem actual_cut7
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 8≤width)
    (q : List Nat) (hp : (rows.getD t []).take 8=q)
    (delta : Fin 2) (he : delta.val=highCarryAt (rows.getD t []) (scalarCarry t) 8) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=(q.getD 7 0+delta.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 7<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 7 =
        ((rows.getD t []).getD 7 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 8)/10 :=
      highCarryAt_eq _ _ 7 hi
    _ = (q.getD 7 0+delta.val)/10 := by
      rw [take_value _ _ 8 7 (by decide) hp,←he]

private theorem actual_cut8
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 9≤width)
    (q : List Nat) (hp : (rows.getD t []).take 9=q)
    (theta : Fin 2) (he : theta.val=highCarryAt (rows.getD t []) (scalarCarry t) 9) :
    highCarryAt (rows.getD t []) (scalarCarry t) 8=(q.getD 8 0+theta.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 8<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 8<9) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 8 =
        ((rows.getD t []).getD 8 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 9)/10 :=
      highCarryAt_eq _ _ 8 hi
    _ = (q.getD 8 0+theta.val)/10 := by
      rw [take_value _ _ 9 8 (by decide) hp,←he]

/-- Three new suffix witnesses extend the SAME accepted S9 width9 profile.
The old cut8/cut7 ports and the new cut9/cut8 ports remain separate. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l n q j : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta theta iota kappa : Fin 2) : Prop where
  prior : Terminal55SevenNineWidthNine.ActualProfile
    width rows base m y v z u r s k x t l A B a b e alpha beta gamma delta epsilon zeta
  source_nine : s.val=9
  nval : n.val=(rows.getD (base+55) []).getD 8 0
  qval : q.val=(rows.getD (base+56) []).getD 8 0
  jval : j.val=(rows.getD (base+57) []).getD 7 0
  theta_cut : theta.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9
  iota_cut : iota.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9
  kappa_cut : kappa.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8
  q55 : (rows.getD (base+55) []).take 9=[7,6,7,m.val,y.val,z.val,r.val,x.val,n.val]
  q56 : (rows.getD (base+56) []).take 9=[14,12,15,9,v.val,u.val,s.val,t.val,q.val]
  q57 : (rows.getD (base+57) []).take 8=
    [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val,j.val]
  q_eq : q.val=ninth56 z.val r.val x.val n.val theta.val
  j_eq : j.val=eighth57 u.val s.val t.val q.val iota.val
  j_same_cut : j.val=(q.val+(t.val+(s.val+u.val/10)/10)/10)%10+
    (t.val+epsilon.val)%10
  cut55_link : (n.val+theta.val)/10=delta.val
  cut56_link : (q.val+iota.val)/10=epsilon.val
  cut57_link : (j.val+kappa.val)/10=zeta.val
  equal_second_nine : beta.val=gamma.val → q.val=9 →
    iota.val=beta.val ∧ kappa.val=beta.val

theorem caps_phase57_five_incoming_ninth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9) :
    ∃ m y v z u r s k x t l n q j : Fin 19,
    ∃ A B a b e alpha beta gamma delta epsilon zeta theta iota kappa : Fin 2,
      ActualProfile width rows base m y v z u r s k x t l n q j
        A B a b e alpha beta gamma delta epsilon zeta theta iota kappa := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,parent⟩ :=
    Terminal55SevenNineWidthNine.caps_phase57_five_incoming_nine_width_nine_profile
      width rows hc base hb hfive hfourth
  let eighth := parent.prior.prior
  let old := parent.prior.prior.prior.prior.prior
  have source_nine : s.val=9 := old.sval.trans hs
  have hw9 : 9≤width := parent.nine_width source_nine
  have hw8 : 8≤width := Nat.le_trans (by decide : 8≤9) hw9
  have choices := seed_values m.val y.val v.val A.val old.prior.prior.seed
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let n0 := (rows.getD (base+55) []).getD 8 0
  have q55raw : (rows.getD (base+55) []).take 9=
      [7,6,7,m.val,y.val,z.val,r.val,x.val,n0] := by
    calc
      _ = (rows.getD (base+55) []).take 8 ++ [n0] :=
        take_succ_getD _ 8 (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw9)
      _ = [7,6,7,m.val,y.val,z.val,r.val,x.val,n0] :=
        congrArg (fun p : List Nat => p ++ [n0]) eighth.q55
  have nb : n0≤18 := ports55.2.2.1 n0
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let n : Fin 19 := ⟨n0,Nat.lt_succ_of_le nb⟩
  have q55 : (rows.getD (base+55) []).take 9=
      [7,6,7,m.val,y.val,z.val,r.val,x.val,n.val] := q55raw
  obtain ⟨theta,theta_cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 9 (by decide) hw9 9 (by decide)
  change (rows.getD (base+56) []).take 9=
    (step 55 ((rows.getD (base+55) []).take 9) theta.val).take 9 at out55
  rw [q55] at out55
  have last55 := (take_value _ _ 9 8 (by decide) out55).trans
    (source_ninth m.val y.val z.val r.val x.val n.val theta.val choices.1 choices.2.1)
  let q : Fin 19 :=
    ⟨ninth56 z.val r.val x.val n.val theta.val,Nat.lt_succ_of_le (ninth56_bound _ _ _ _ _)⟩
  have qval : q.val=(rows.getD (base+56) []).getD 8 0 := last55.symm
  have ports56 := edge_ports width (base+56) _ _
    (actual_edge width rows hc _ (phase_lt base 56 hb (by decide)))
  have q56 : (rows.getD (base+56) []).take 9=
      [14,12,15,9,v.val,u.val,s.val,t.val,q.val] := by
    calc
      _ = (rows.getD (base+56) []).take 8 ++ [(rows.getD (base+56) []).getD 8 0] :=
        take_succ_getD _ 8 (by rw [ports56.1]; exact Nat.lt_of_lt_of_le (by decide) hw9)
      _ = (rows.getD (base+56) []).take 8 ++ [q.val] :=
        congrArg (fun h : Nat => (rows.getD (base+56) []).take 8 ++ [h]) qval.symm
      _ = [14,12,15,9,v.val,u.val,s.val,t.val,q.val] :=
        congrArg (fun p : List Nat => p ++ [q.val]) eighth.q56
  obtain ⟨iota,iota_cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 9 (by decide) hw9 8 (by decide)
  change (rows.getD (base+57) []).take 8=
    (step 56 ((rows.getD (base+56) []).take 9) iota.val).take 8 at out56
  rw [q56] at out56
  have last56 := (take_value _ _ 8 7 (by decide) out56).trans
    (moving_ninth v.val u.val s.val t.val q.val iota.val choices.2.2)
  let j : Fin 19 :=
    ⟨eighth57 u.val s.val t.val q.val iota.val,Nat.lt_succ_of_le (eighth57_bound _ _ _ _ _)⟩
  have jval : j.val=(rows.getD (base+57) []).getD 7 0 := last56.symm
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have q57 : (rows.getD (base+57) []).take 8=
      [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val,j.val] := by
    calc
      _ = (rows.getD (base+57) []).take 7 ++ [(rows.getD (base+57) []).getD 7 0] :=
        take_succ_getD _ 7 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw8)
      _ = (rows.getD (base+57) []).take 7 ++ [j.val] :=
        congrArg (fun h : Nat => (rows.getD (base+57) []).take 7 ++ [h]) jval.symm
      _ = [8,9,5,10+v.val,Terminal55SevenSixth.fifth57 v.val u.val b.val,k.val,l.val,j.val] :=
        congrArg (fun p : List Nat => p ++ [j.val]) eighth.q57
  have link55 := actual_cut8 width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) hw9 _ q55 theta theta_cut
  have first : (n.val+theta.val)/10=delta.val := link55.symm.trans eighth.delta_cut.symm
  have link56 := actual_cut8 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw9 _ q56 iota iota_cut
  have second : (q.val+iota.val)/10=epsilon.val := link56.symm.trans eighth.epsilon_cut.symm
  let kappa : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8,
      Nat.lt_succ_of_le (ports57.2.2.2.2.1 8)⟩
  have kappa_cut : kappa.val=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8 := rfl
  have link57 := actual_cut7 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw8 _ q57 kappa kappa_cut
  have third : (j.val+kappa.val)/10=zeta.val := link57.symm.trans eighth.zeta_cut.symm
  have j_eq : j.val=eighth57 u.val s.val t.val q.val iota.val := rfl
  have j_same_cut : j.val=(q.val+(t.val+(s.val+u.val/10)/10)/10)%10+
      (t.val+epsilon.val)%10 := by
    change (q.val+(t.val+(s.val+u.val/10)/10)/10)%10+(t.val+(q.val+iota.val)/10)%10=
      (q.val+(t.val+(s.val+u.val/10)/10)/10)%10+(t.val+epsilon.val)%10
    rw [second]
  have equal_second_nine : beta.val=gamma.val → q.val=9 →
      iota.val=beta.val ∧ kappa.val=beta.val := by
    intro heq hq
    have bits : beta.val=0 ∨ beta.val=1 := by have bound := beta.isLt; omega
    have corner : (beta.val=0 ∧ u.val≤9 ∧ t.val=0 ∧ zeta.val=0) ∨
        (beta.val=1 ∧ 10≤u.val ∧ t.val=18 ∧ zeta.val=1) := by
      rcases bits with h0 | h1
      · have selected := eighth.equal_zero source_nine h0 (heq.symm.trans h0)
        exact Or.inl ⟨h0,selected.1,selected.2.1,selected.2.2.2⟩
      · have selected := eighth.equal_one source_nine h1 (heq.symm.trans h1)
        exact Or.inr ⟨h1,selected.1,selected.2.1,selected.2.2.2⟩
    have value : j.val=eighth57 u.val 9 t.val 9 iota.val := by
      simpa only [source_nine,hq] using j_eq
    exact equal_ninth_nine u.val t.val j.val beta.val zeta.val iota.val kappa.val
      (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ iota.isLt)
      (Nat.le_of_lt_succ kappa.isLt) corner value third
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,{
    prior := parent
    source_nine := source_nine
    nval := rfl
    qval := qval
    jval := jval
    theta_cut := theta_cut
    iota_cut := iota_cut
    kappa_cut := kappa_cut
    q55 := q55
    q56 := q56
    q57 := q57
    q_eq := rfl
    j_eq := j_eq
    j_same_cut := j_same_cut
    cut55_link := first
    cut56_link := second
    cut57_link := third
    equal_second_nine := equal_second_nine }⟩

theorem caps_phase57_five_incoming_ninth_equations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9) :
    (rows.getD (base+56) []).getD 8 0=
      ninth56 ((rows.getD (base+55) []).getD 5 0)
        ((rows.getD (base+55) []).getD 6 0) ((rows.getD (base+55) []).getD 7 0)
        ((rows.getD (base+55) []).getD 8 0)
        (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9) ∧
    (rows.getD (base+57) []).getD 7 0=
      (((rows.getD (base+56) []).getD 8 0+
        ((rows.getD (base+56) []).getD 7 0+
          ((rows.getD (base+56) []).getD 6 0+(rows.getD (base+56) []).getD 5 0/10)/10)/10)%10+
      ((rows.getD (base+56) []).getD 7 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8)%10) ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=
      ((rows.getD (base+55) []).getD 8 0+
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 9)/10 ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8=
      ((rows.getD (base+56) []).getD 8 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9)/10 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=
      ((rows.getD (base+57) []).getD 7 0+
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8)/10 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,p⟩ :=
    caps_phase57_five_incoming_ninth_profile width rows hc base hb hfive hfourth hs
  let eighth := p.prior.prior.prior
  let old := p.prior.prior.prior.prior.prior.prior
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [p.qval,old.prior.prior.zval,old.rval,eighth.xval,p.nval,p.theta_cut] using p.q_eq
  · simpa only [p.jval,p.qval,eighth.tval,old.sval,old.prior.prior.uval,eighth.epsilon_cut] using p.j_same_cut
  · simpa only [eighth.delta_cut,p.nval,p.theta_cut] using p.cut55_link.symm
  · simpa only [eighth.epsilon_cut,p.qval,p.iota_cut] using p.cut56_link.symm
  · simpa only [eighth.zeta_cut,p.jval,p.kappa_cut] using p.cut57_link.symm

theorem caps_phase57_five_incoming_second_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)
    (hq : (rows.getD (base+56) []).getD 8 0=9) :
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 9=
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 8=
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,p⟩ :=
    caps_phase57_five_incoming_ninth_profile width rows hc base hb hfive hfourth hs
  let old := p.prior.prior.prior.prior.prior.prior
  have equal : beta.val=gamma.val := old.beta_cut.trans (heq.trans old.gamma_cut.symm)
  have answer := p.equal_second_nine equal (p.qval.trans hq)
  simpa only [p.iota_cut,p.kappa_cut,old.beta_cut] using answer

#print axioms caps_phase57_five_incoming_ninth_profile
#print axioms caps_phase57_five_incoming_ninth_equations
#print axioms caps_phase57_five_incoming_second_nine_ports
end W20ScalarT240.Terminal55SevenNinth
