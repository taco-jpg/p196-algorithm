import P196.W20ScalarT240.Terminal55SevenNineEqualWidthTenAlgebra
import P196.W20ScalarT240.Terminal55SevenNineWidthNine

namespace W20ScalarT240.Terminal55SevenNineEqualWidthTen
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

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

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

private theorem actual_physical_equal_false
    (rows : List (List Nat)) (hc : capsB 9 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenNineWidthNine.ActualProfile 9 rows base m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta)
    (hs : s.val=9) (heq : beta.val=gamma.val) : False := by
  let eighth := p.prior.prior
  let old := p.prior.prior.prior.prior.prior
  have bits : beta.val=0 ∨ beta.val=1 := by have h := beta.isLt; omega
  have corner : (beta.val=0 ∧ u.val≤9 ∧ t.val=0) ∨
      (beta.val=1 ∧ 10≤u.val ∧ t.val=18) := by
    rcases bits with h0 | h1
    · have hgamma : gamma.val=0 := heq.symm.trans h0
      have selected := eighth.equal_zero hs h0 hgamma
      exact Or.inl ⟨h0,selected.1,selected.2.1⟩
    · have hgamma : gamma.val=1 := heq.symm.trans h1
      have selected := eighth.equal_one hs h1 hgamma
      exact Or.inr ⟨h1,selected.1,selected.2.1⟩
  have low_corner := equal_corner_low u.val t.val beta.val
    (Nat.le_of_lt_succ u.isLt) corner
  have edge56 := actual_edge 9 rows hc (base+56) (by omega)
  have edge57 := actual_edge 9 rows hc (base+57) (by omega)
  have edge58 := actual_edge 9 rows hc (base+58) (by omega)
  have next56 : (base+56+1)%240=base+57 := by omega
  have next57 : (base+57+1)%240=base+58 := by omega
  have next58 : (base+58+1)%240=base+59 := by omega
  rw [next56] at edge56
  rw [next57] at edge57
  rw [next58] at edge58
  have ports56 := edge_ports 9 (base+56) _ _ edge56
  have ports57 := edge_ports 9 (base+57) _ _ edge57
  have ports58 := edge_ports 9 (base+58) _ _ edge58
  have hi56seven : 7<(rows.getD (base+56) []).length := by rw [ports56.1]; decide
  have hi56eight : 8<(rows.getD (base+56) []).length := by rw [ports56.1]; decide
  have hi57seven : 7<(rows.getD (base+57) []).length := by rw [ports57.1]; decide
  have hi58seven : 7<(rows.getD (base+58) []).length := by rw [ports58.1]; decide
  have hi58eight : 8<(rows.getD (base+58) []).length := by rw [ports58.1]; decide
  have choices := seed_values m.val y.val v.val A.val old.prior.prior.seed
  have low56seven : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 7=u.val/10 := by
    unfold lowCarryAt
    rw [old.q56,hs]
    exact Terminal55SevenNine.low56_prefix v.val u.val _ choices.2.2
      (Nat.le_of_lt_succ u.isLt) (leftLow_le_one _ _)
  have source_eighth : (rows.getD (base+56) []).getD 7 0=t.val := eighth.tval.symm
  have low56eight : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 8=beta.val := by
    rw [lowCarryAt_succ _ _ 7 hi56seven,source_eighth,low56seven]
    exact low_corner.2
  have clock56 : clock (base+56)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance56 : advance (base+56)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have value57 := moving_cell 9 (base+56) _ _ edge56 clock56 advance56 7 (by decide)
  rw [lowDigitAt_eq _ _ 8 hi56eight,highDigitAt_eq _ _ 7 hi56seven,
    low56eight,physical_ninth rows hc (base+56) (by omega),
    physical_cut8 rows hc (base+56) (by omega),source_eighth,low_corner.1] at value57
  have value57same : (rows.getD (base+57) []).getD 7 0=physical57 base beta.val :=
    value57
  have low57seven := lowCarryAt_le_one (rows.getD (base+57) [])
    (leftLow (base+57) (cut (base+57))) 7 ports57.2.2.1 (leftLow_le_one _ _)
  have low58seven := lowCarryAt_le_one (rows.getD (base+58) [])
    (leftLow (base+58) (cut (base+58))) 7 ports58.2.2.1 (leftLow_le_one _ _)
  have odd57 := caps_odd_tail_carry 9 rows hc (base+57) (by omega) (by omega)
  change lowCarryAt (rows.getD (base+57) [])
    (leftLow (base+57) (cut (base+57))) 8=scalarCarry (base+57) at odd57
  rw [lowCarryAt_succ _ _ 7 hi57seven,value57same] at odd57
  have clock57 : clock (base+57)=0 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance57 : advance (base+57)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have value58 := nonmoving_cell 9 (base+57) _ _ edge57 clock57 advance57 7 (by decide)
  rw [lowDigitAt_eq _ _ 7 hi57seven,highDigitAt_eq _ _ 7 hi57seven,
    value57same,physical_cut8 rows hc (base+57) (by omega)] at value58
  have value58same : (rows.getD (base+58) []).getD 7 0=
      physical58 base beta.val
        (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7) :=
    value58
  have clock58 : clock (base+58)=1 := by rcases hb with rfl | rfl | rfl <;> rfl
  have advance58 : advance (base+58)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have value59 := shifted_cell 9 (base+58) _ _ edge58 clock58 advance58 8 (by decide) (by decide)
  rw [lowDigitAt_eq _ _ 8 hi58eight,highDigitAt_eq _ _ 7 hi58seven,
    physical_cut8 rows hc (base+58) (by omega),lowCarryAt_succ _ _ 7 hi58seven,
    physical_ninth rows hc (base+58) (by omega),
    physical_ninth rows hc (base+59) (by omega),value58same] at value59
  have tail59 : physical59 base beta.val
      (lowCarryAt (rows.getD (base+57) []) (leftLow (base+57) (cut (base+57))) 7)
      (lowCarryAt (rows.getD (base+58) []) (leftLow (base+58) (cut (base+58))) 7)=
      scalar (base+59) := value59.symm
  exact physical_equal_width_nine_excluded base beta.val _ _ hb
    (Nat.le_of_lt_succ beta.isLt) low57seven low58seven odd57 tail59

/-- The complete accepted ninth-width profile is retained. Equality of the
old actual56cut7 and57cut6 ports forces one further physical column. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2) : Prop where
  prior : Terminal55SevenNineWidthNine.ActualProfile
    width rows base m y v z u r s k x t l A B a b e alpha beta gamma delta epsilon zeta
  equal_width : s.val=9 → beta.val=gamma.val → 10≤width

theorem caps_phase57_five_incoming_nine_equal_width_ten_profile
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
    Terminal55SevenNineWidthNine.caps_phase57_five_incoming_nine_width_nine_profile
      width rows hc base hb hfive hfourth
  have equal_width : s.val=9 → beta.val=gamma.val → 10≤width := by
    intro hs heq
    have lower := p.nine_width hs
    have not_nine : width≠9 := by
      intro hw
      have hc9 : capsB 9 rows=true := by simpa only [hw] using hc
      have p9 : Terminal55SevenNineWidthNine.ActualProfile
          9 rows base m y v z u r s k x t l
          A B a b e alpha beta gamma delta epsilon zeta := by
        simpa only [hw] using p
      exact actual_physical_equal_false rows hc9 base hb m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta p9 hs heq
    omega
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,{
    prior := p
    equal_width := equal_width }⟩

theorem caps_phase57_five_incoming_nine_equal_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) : 10≤width := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_nine_equal_width_ten_profile width rows hc base hb hfive hfourth
  let old := p.prior.prior.prior.prior.prior.prior
  have equal : beta.val=gamma.val := old.beta_cut.trans (heq.trans old.gamma_cut.symm)
  exact p.equal_width (old.sval.trans hs) equal

#print axioms caps_phase57_five_incoming_nine_equal_width_ten_profile
#print axioms caps_phase57_five_incoming_nine_equal_width_ten
end W20ScalarT240.Terminal55SevenNineEqualWidthTen
