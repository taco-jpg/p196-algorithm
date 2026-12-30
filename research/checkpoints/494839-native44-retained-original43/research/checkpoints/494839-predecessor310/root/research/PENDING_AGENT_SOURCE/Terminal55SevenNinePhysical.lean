import P196.W20ScalarT240.Terminal55SevenNinePhysicalAlgebra
import P196.W20ScalarT240.Terminal55SevenNinthActual

namespace W20ScalarT240.Terminal55SevenNinePhysical
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem nonmoving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=0) (ha : advance t≠1)
    (i : Nat) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,↓reduceIte] at hr
  exact ht.symm.trans hr

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi : i<width) (hn : i≠0) :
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
  simp only [hg,Nat.one_ne_zero,hn,↓reduceIte] at hr
  exact ht.symm.trans hr

private theorem physical_ninth (rows : List (List Nat))
    (hc : capsB 9 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 8 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 9 rows hc t ht

private theorem physical_cut9 (rows : List (List Nat))
    (hc : capsB 9 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 9=scalarCarry t := by
  have ports := edge_ports 9 t _ _ (actual_edge 9 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut8 (rows : List (List Nat))
    (hc : capsB 9 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 8=scalarCarry t := by
  have ports := edge_ports 9 t _ _ (actual_edge 9 rows hc t ht)
  have hi : 8<(rows.getD t []).length := by rw [ports.1]; decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 8 =
        ((rows.getD t []).getD 8 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 9)/10 :=
      highCarryAt_eq _ _ 8 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_ninth rows hc t ht,physical_cut9 rows hc t ht]
    _ = scalarCarry t := (scalar_facts_all t).2.2.1

private theorem actual_physical57_pairs
    (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (j : Nat) (hj : j≤18) (jval : j=(rows.getD (base+57) []).getD 7 0) :
    Physical57Pairs base j
      (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7) := by
  have edge57 := actual_edge 9 rows hc (base+57) (by omega)
  have edge58 := actual_edge 9 rows hc (base+58) (by omega)
  have next57 : (base+57+1)%240=base+58 := by omega
  have next58 : (base+58+1)%240=base+59 := by omega
  rw [next57] at edge57
  rw [next58] at edge58
  have ports57 := edge_ports 9 (base+57) _ _ edge57
  have ports58 := edge_ports 9 (base+58) _ _ edge58
  have hi57seven : 7<(rows.getD (base+57) []).length := by rw [ports57.1]; decide
  have hi58seven : 7<(rows.getD (base+58) []).length := by rw [ports58.1]; decide
  have hi58eight : 8<(rows.getD (base+58) []).length := by rw [ports58.1]; decide
  have low57seven := lowCarryAt_le_one (rows.getD (base+57) [])
    (leftLow (base+57) (cut (base+57))) 7 ports57.2.2.1 (leftLow_le_one _ _)
  have low58seven := lowCarryAt_le_one (rows.getD (base+58) [])
    (leftLow (base+58) (cut (base+58))) 7 ports58.2.2.1 (leftLow_le_one _ _)
  have odd57 := caps_odd_tail_carry 9 rows hc (base+57) (by omega) (by omega)
  change lowCarryAt (rows.getD (base+57) [])
    (leftLow (base+57) (cut (base+57))) 8=scalarCarry (base+57) at odd57
  rw [lowCarryAt_succ _ _ 7 hi57seven,←jval] at odd57
  have clock57 : clock (base+57)=0 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance57 : advance (base+57)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have value58 := nonmoving_cell 9 (base+57) _ _ edge57 clock57 advance57 7 (by decide)
  rw [lowDigitAt_eq _ _ 7 hi57seven,highDigitAt_eq _ _ 7 hi57seven,
    ←jval,physical_cut8 rows hc (base+57) (by omega)] at value58
  have value58same : (rows.getD (base+58) []).getD 7 0=
      following58 base j
        (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7) :=
    value58
  have clock58 : clock (base+58)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance58 : advance (base+58)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have value59 := shifted_cell 9 (base+58) _ _ edge58 clock58 advance58 8 (by decide) (by decide)
  rw [lowDigitAt_eq _ _ 8 hi58eight,highDigitAt_eq _ _ 7 hi58seven,
    physical_cut8 rows hc (base+58) (by omega),lowCarryAt_succ _ _ 7 hi58seven,
    physical_ninth rows hc (base+58) (by omega),
    physical_ninth rows hc (base+59) (by omega),value58same] at value59
  have tail59 : following59 base
      (following58 base j
        (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7))
      (lowCarryAt (rows.getD (base+58) []) (leftLow (base+58) (cut (base+58))) 7)=
      scalar (base+59) := value59.symm
  exact physical57_pairs base j _ _ hb hj low57seven low58seven odd57 tail59

private theorem actual_physical_source
    (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l n q j : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta theta iota kappa : Fin 2)
    (p : Terminal55SevenNinth.ActualProfile 9 rows base m y v z u r s k x t l n q j
      A B a b e alpha beta gamma delta epsilon zeta theta iota kappa) :
    PhysicalNineSource base t.val j.val beta.val gamma.val := by
  let eighth := p.prior.prior.prior
  have qphysical : q.val=scalar (base+56) :=
    p.qval.trans (physical_ninth rows hc (base+56) (by omega))
  have iphysical : iota.val=scalarCarry (base+56) :=
    p.iota_cut.trans (physical_cut9 rows hc (base+56) (by omega))
  have ephysical : epsilon.val=scalarCarry (base+56) :=
    eighth.epsilon_cut.trans (physical_cut8 rows hc (base+56) (by omega))
  have kphysical : kappa.val=scalarCarry (base+57) :=
    p.kappa_cut.trans (physical_cut8 rows hc (base+57) (by omega))
  have lvalue : l.val=Terminal55SevenEighth.seventh57 u.val 9 t.val
      (scalarCarry (base+56)) := by
    simpa only [p.source_nine,ephysical] using eighth.l_eq
  have jvalue : j.val=Terminal55SevenNinth.eighth57 u.val 9 t.val
      (scalar (base+56)) (scalarCarry (base+56)) := by
    simpa only [p.source_nine,qphysical,iphysical] using p.j_eq
  have bvalue : beta.val=(t.val+scalarCarry (base+56))/10 := by
    simpa only [ephysical] using eighth.cut56_link.symm
  have zvalue : zeta.val=(j.val+scalarCarry (base+57))/10 := by
    simpa only [kphysical] using p.cut57_link.symm
  have gvalue : gamma.val=(l.val+(j.val+scalarCarry (base+57))/10)/10 := by
    calc
      gamma.val = (l.val+zeta.val)/10 := eighth.cut57_link.symm
      _ = (l.val+(j.val+scalarCarry (base+57))/10)/10 := by rw [zvalue]
  have selected := actual_physical57_pairs rows hc base hb j.val
    (Nat.le_of_lt_succ j.isLt) p.jval
  have ports57 := edge_ports 9 (base+57) _ _
    (actual_edge 9 rows hc (base+57) (by omega))
  have hi57six : 6<(rows.getD (base+57) []).length := by rw [ports57.1]; decide
  have low57six := lowCarryAt_le_one (rows.getD (base+57) [])
    (leftLow (base+57) (cut (base+57))) 6 ports57.2.2.1 (leftLow_le_one _ _)
  have low_link : lowCarryAt (rows.getD (base+57) [])
      (leftLow (base+57) (cut (base+57))) 7=
      (l.val+lowCarryAt (rows.getD (base+57) [])
        (leftLow (base+57) (cut (base+57))) 6)/10 := by
    rw [lowCarryAt_succ _ _ 6 hi57six,←eighth.lval]
  rw [low_link] at selected
  exact physical_nine_source base u.val t.val l.val j.val _ beta.val gamma.val
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ t.isLt) low57six
    lvalue jvalue bvalue gvalue selected

/-- The complete incoming ninth profile is retained. At physical width9,
the eighth56/eighth57 coefficients and the old moving ports are correlated. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l n q j : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta theta iota kappa : Fin 2) : Prop where
  prior : Terminal55SevenNinth.ActualProfile
    width rows base m y v z u r s k x t l n q j
      A B a b e alpha beta gamma delta epsilon zeta theta iota kappa
  physical57 : width=9 → Physical57Pairs base j.val
    (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7)
  physical_source : width=9 → PhysicalNineSource base t.val j.val beta.val gamma.val

theorem caps_phase57_five_incoming_nine_physical_profile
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
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,parent⟩ :=
    Terminal55SevenNinth.caps_phase57_five_incoming_ninth_profile
      width rows hc base hb hfive hfourth hs
  have physical57 : width=9 → Physical57Pairs base j.val
      (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7) := by
    intro hw
    have hc9 : capsB 9 rows=true := by simpa only [hw] using hc
    exact actual_physical57_pairs rows hc9 base hb j.val (Nat.le_of_lt_succ j.isLt) parent.jval
  have physical_source : width=9 → PhysicalNineSource base t.val j.val beta.val gamma.val := by
    intro hw
    have hc9 : capsB 9 rows=true := by simpa only [hw] using hc
    have p9 : Terminal55SevenNinth.ActualProfile
        9 rows base m y v z u r s k x t l n q j
          A B a b e alpha beta gamma delta epsilon zeta theta iota kappa := by
      simpa only [hw] using parent
    exact actual_physical_source rows hc9 base hb m y v z u r s k x t l n q j
      A B a b e alpha beta gamma delta epsilon zeta theta iota kappa p9
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,{
    prior := parent
    physical57 := physical57
    physical_source := physical_source }⟩

theorem caps_phase57_five_incoming_width_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9) (hw : width=9) :
    PhysicalNineSource base ((rows.getD (base+56) []).getD 7 0)
      ((rows.getD (base+57) []).getD 7 0)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,n,q,j,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,theta,iota,kappa,p⟩ :=
    caps_phase57_five_incoming_nine_physical_profile width rows hc base hb hfive hfourth hs
  let eighth := p.prior.prior.prior.prior
  let old := p.prior.prior.prior.prior.prior.prior.prior
  have answer := p.physical_source hw
  simpa only [eighth.tval,p.prior.jval,old.beta_cut,old.gamma_cut] using answer

#print axioms caps_phase57_five_incoming_nine_physical_profile
#print axioms caps_phase57_five_incoming_width_nine_values
end W20ScalarT240.Terminal55SevenNinePhysical
