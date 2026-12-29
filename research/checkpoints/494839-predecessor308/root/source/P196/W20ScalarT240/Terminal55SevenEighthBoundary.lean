import P196.W20ScalarT240.Terminal55SevenEighthBoundaryAlgebra
import P196.W20ScalarT240.Terminal55SevenEighthActual

namespace W20ScalarT240.Terminal55SevenEighthBoundary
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

private theorem physical_eighth (rows : List (List Nat))
    (hc : capsB 8 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 7 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 8 rows hc t ht

private theorem physical_cut8 (rows : List (List Nat))
    (hc : capsB 8 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 8=scalarCarry t := by
  have ports := edge_ports 8 t _ _ (actual_edge 8 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut7 (rows : List (List Nat))
    (hc : capsB 8 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=scalarCarry t := by
  have ports := edge_ports 8 t _ _ (actual_edge 8 rows hc t ht)
  have hi : 7<(rows.getD t []).length := by rw [ports.1]; decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 7 =
        ((rows.getD t []).getD 7 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 8)/10 :=
      highCarryAt_eq _ _ 7 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_eighth rows hc t ht,physical_cut8 rows hc t ht]
    _ = scalarCarry t := (scalar_facts_all t).2.2.1

private theorem actual_physical
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenEighth.ActualProfile 8 rows base m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta) :
    PhysicalEight base x.val t.val alpha.val beta.val delta.val epsilon.val zeta.val := by
  let old := p.prior.prior.prior
  have hx := p.xval.trans (physical_eighth rows hc (base+55) (by omega))
  have ht := p.tval.trans (physical_eighth rows hc (base+56) (by omega))
  have ha := old.alpha_cut.trans (physical_cut7 rows hc (base+55) (by omega))
  have hb7 := old.beta_cut.trans (physical_cut7 rows hc (base+56) (by omega))
  have hd := p.delta_cut.trans (physical_cut8 rows hc (base+55) (by omega))
  have he := p.epsilon_cut.trans (physical_cut8 rows hc (base+56) (by omega))
  have hzeta := p.zeta_cut.trans (physical_cut7 rows hc (base+57) (by omega))
  rcases hb with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,hx,ht,ha,hb7,hd,he,hzeta⟩
  · exact Or.inr (Or.inl ⟨rfl,hx,ht,ha,hb7,hd,he,hzeta⟩)
  · exact Or.inr (Or.inr ⟨rfl,hx,ht,ha,hb7,hd,he,hzeta⟩)

private theorem actual_nine_source
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenEighth.ActualProfile 8 rows base m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta) (hs : s.val=9) :
    NineSourceEight base z.val u.val r.val a.val l.val gamma.val := by
  let old := p.prior.prior.prior
  have source_nine : Terminal55SevenSeventh.seventh56 z.val r.val alpha.val=9 :=
    old.s_eq.symm.trans hs
  have value : l.val=Terminal55SevenEighth.seventh57 u.val 9 t.val epsilon.val := by
    simpa only [hs] using p.l_eq
  exact nine_source_at_eight base z.val u.val r.val a.val x.val t.val l.val
    alpha.val beta.val gamma.val delta.val epsilon.val zeta.val
    (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ u.isLt)
    (Nat.le_of_lt_succ r.isLt) source_nine old.cut55_link
    old.prior.prior.u_eq p.t_eq value p.cut57_link
    (actual_physical rows hc base hb m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta p)

private theorem actual_last57
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (v h k l : Nat) (hv : v=3 ∨ v=7)
    (hp : (rows.getD (base+57) []).take 7=[8,9,5,10+v,h,k,l]) :
    last57 h k l (scalar (base+57)) (scalarCarry (base+57))=scalar (base+58) := by
  have ports57 := edge_ports 8 (base+57) _ _
    (actual_edge 8 rows hc _ (phase_lt base 57 hb (by decide)))
  have q57 : (rows.getD (base+57) []).take 8=
      [8,9,5,10+v,h,k,l,scalar (base+57)] := by
    calc
      _ = (rows.getD (base+57) []).take 7 ++ [(rows.getD (base+57) []).getD 7 0] :=
        take_succ_getD _ 7 (by rw [ports57.1]; decide)
      _ = [8,9,5,10+v,h,k,l,scalar (base+57)] := by
        rw [hp,physical_eighth rows hc (base+57) (phase_lt base 57 hb (by decide))]
        rfl
  obtain ⟨f,hf,out⟩ := actual_forward 8 rows hc base hb
    57 (by decide) 8 (by decide) (by decide) 8 (by decide)
  have fval : f.val=scalarCarry (base+57) :=
    hf.trans (physical_cut8 rows hc (base+57) (phase_lt base 57 hb (by decide)))
  change (rows.getD (base+58) []).take 8=
    (step 57 ((rows.getD (base+57) []).take 8) f.val).take 8 at out
  rw [q57,fval] at out
  have value := (take_value _ _ 8 7 (by decide) out).trans
    (last57_literal v h k l (scalar (base+57)) (scalarCarry (base+57)) hv)
  exact value.symm.trans (physical_eighth rows hc (base+58) (phase_lt base 58 hb (by decide)))

private theorem actual_nine_base
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenEighth.ActualProfile 8 rows base m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta) (hs : s.val=9) : base=160 := by
  let old := p.prior.prior.prior
  have source := actual_nine_source rows hc base hb m y v z u r s k x t l
    A B a b e alpha beta gamma delta epsilon zeta p hs
  have choices := seed_values m.val y.val v.val A.val old.prior.prior.seed
  have tail := actual_last57 rows hc base hb v.val
    (Terminal55SevenSixth.fifth57 v.val u.val b.val) k.val l.val choices.2.2 p.q57
  have ports57 := edge_ports 8 (base+57) _ _
    (actual_edge 8 rows hc _ (phase_lt base 57 hb (by decide)))
  have fifth_bound : Terminal55SevenSixth.fifth57 v.val u.val b.val≤18 :=
    ports57.2.2.1 _ (List.mem_of_mem_take (by rw [p.q57]; simp))
  have not_early : ¬(base=0 ∨ base=80) := by
    intro early
    exact physical57_nine_early_excluded base z.val u.val r.val a.val l.val gamma.val
      (Terminal55SevenSixth.fifth57 v.val u.val b.val) k.val
      (Nat.le_of_lt_succ u.isLt) fifth_bound (Nat.le_of_lt_succ k.isLt) source early tail
  omega

private theorem actual_nine_unequal
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenEighth.ActualProfile 8 rows base m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta) (hs : s.val=9) : beta.val≠gamma.val := by
  have physical := actual_physical rows hc base hb m y v z u r s k x t l
    A B a b e alpha beta gamma delta epsilon zeta p
  have tails : t.val=14 ∨ t.val=2 ∨ t.val=8 := by
    rcases physical with ⟨_,_,ht,_,_,_,_,_⟩ | ⟨_,_,ht,_,_,_,_,_⟩ |
      ⟨_,_,ht,_,_,_,_,_⟩ <;> omega
  intro equal
  have bit : beta.val=0 ∨ beta.val=1 := by have h := beta.isLt; omega
  rcases bit with h0 | h1
  · have hgamma : gamma.val=0 := equal.symm.trans h0
    have corner := p.equal_zero hs h0 hgamma
    omega
  · have hgamma : gamma.val=1 := equal.symm.trans h1
    have corner := p.equal_one hs h1 hgamma
    omega

/-- The full incoming eighth profile is retained. Its physical width8 fiber
records all scalar ports, and its seventh-nine fiber can occur only at base160. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2) : Prop where
  prior : Terminal55SevenEighth.ActualProfile width rows base m y v z u r s k x t l
    A B a b e alpha beta gamma delta epsilon zeta
  physical : width=8 →
    PhysicalEight base x.val t.val alpha.val beta.val delta.val epsilon.val zeta.val
  nine_source : width=8 → s.val=9 →
    NineSourceEight base z.val u.val r.val a.val l.val gamma.val
  nine_base : width=8 → s.val=9 → base=160
  nine_unequal : width=8 → s.val=9 → beta.val≠gamma.val
  equal_width : s.val=9 → beta.val=gamma.val → 9≤width
  early_width : (base=0 ∨ base=80) → s.val=9 → 9≤width

theorem caps_phase57_five_incoming_eighth_boundary_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k x t l : Fin 19,
    ∃ A B a b e alpha beta gamma delta epsilon zeta : Fin 2,
      ActualProfile width rows base m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    Terminal55SevenEighth.caps_phase57_five_incoming_eighth_profile
      width rows hc base hb hfive hfourth
  have at_eight (hw : width=8) : capsB 8 rows=true ∧
      Terminal55SevenEighth.ActualProfile 8 rows base m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta := by
    simpa only [hw] using (show capsB width rows=true ∧
      Terminal55SevenEighth.ActualProfile width rows base m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta from ⟨hc,p⟩)
  have physical : width=8 →
      PhysicalEight base x.val t.val alpha.val beta.val delta.val epsilon.val zeta.val := by
    intro hw
    exact actual_physical rows (at_eight hw).1 base hb m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta (at_eight hw).2
  have nine_source : width=8 → s.val=9 →
      NineSourceEight base z.val u.val r.val a.val l.val gamma.val := by
    intro hw hs
    exact actual_nine_source rows (at_eight hw).1 base hb m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta (at_eight hw).2 hs
  have nine_base : width=8 → s.val=9 → base=160 := by
    intro hw hs
    exact actual_nine_base rows (at_eight hw).1 base hb m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta (at_eight hw).2 hs
  have nine_unequal : width=8 → s.val=9 → beta.val≠gamma.val := by
    intro hw hs
    exact actual_nine_unequal rows (at_eight hw).1 base hb m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta (at_eight hw).2 hs
  have equal_width : s.val=9 → beta.val=gamma.val → 9≤width := by
    intro hs heq
    have lower := p.prior.width_eight
    have not_eight : width≠8 := by
      intro hw
      exact nine_unequal hw hs heq
    omega
  have early_width : (base=0 ∨ base=80) → s.val=9 → 9≤width := by
    intro early hs
    have lower := p.prior.width_eight
    have not_eight : width≠8 := by
      intro hw
      have selected := nine_base hw hs
      omega
    omega
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,{
    prior := p
    physical := physical
    nine_source := nine_source
    nine_base := nine_base
    nine_unequal := nine_unequal
    equal_width := equal_width
    early_width := early_width }⟩

theorem caps_phase57_five_incoming_width_eight_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) (hw : width=8) :
    PhysicalEight base ((rows.getD (base+55) []).getD 7 0)
      ((rows.getD (base+56) []).getD 7 0)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7) := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_boundary_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior.prior
  have answer := p.physical hw
  simpa only [p.prior.xval,p.prior.tval,old.alpha_cut,old.beta_cut,
    p.prior.delta_cut,p.prior.epsilon_cut,p.prior.zeta_cut] using answer

theorem caps_phase57_five_incoming_width_eight_nine_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) (hw : width=8)
    (hs : (rows.getD (base+56) []).getD 6 0=9) :
    base=160 ∧
    NineSourceEight base ((rows.getD (base+55) []).getD 5 0)
      ((rows.getD (base+56) []).getD 5 0) ((rows.getD (base+55) []).getD 6 0)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6)
      ((rows.getD (base+57) []).getD 6 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) ∧
    (rows.getD (base+56) []).getD 5 0%2=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_boundary_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior.prior
  have hs9 : s.val=9 := old.sval.trans hs
  have selected := p.nine_base hw hs9
  have source := p.nine_source hw hs9
  have parity := nine_source_parity base z.val u.val r.val a.val l.val gamma.val
    (Nat.le_of_lt_succ z.isLt) source
  have odd : u.val%2=1 := by simpa only [selected,↓reduceIte] using parity
  refine ⟨selected,?_,?_⟩
  · simpa only [old.prior.prior.zval,old.prior.prior.uval,old.rval,
      old.prior.prior.acut,p.prior.lval,old.gamma_cut] using source
  · simpa only [old.prior.prior.uval] using odd

theorem caps_phase57_five_incoming_nine_equal_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) : 9≤width := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_boundary_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior.prior
  have equal : beta.val=gamma.val := old.beta_cut.trans (heq.trans old.gamma_cut.symm)
  exact p.equal_width (old.sval.trans hs) equal

theorem caps_phase57_five_incoming_nine_early_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (early : base=0 ∨ base=80) : 9≤width := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_eighth_boundary_profile width rows hc base hb hfive hfourth
  exact p.early_width early (p.prior.prior.prior.prior.sval.trans hs)

#print axioms caps_phase57_five_incoming_eighth_boundary_profile
#print axioms caps_phase57_five_incoming_width_eight_values
#print axioms caps_phase57_five_incoming_width_eight_nine_source
#print axioms caps_phase57_five_incoming_nine_equal_width_nine
#print axioms caps_phase57_five_incoming_nine_early_width_nine
end W20ScalarT240.Terminal55SevenEighthBoundary
