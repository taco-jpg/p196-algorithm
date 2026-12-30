import P196.W20ScalarT240.Terminal55SevenEighthBoundary

namespace W20ScalarT240.Terminal55SevenNineWidthNine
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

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

private theorem large_seventh (l a : Nat) (hl : 17≤l) (hu : l≤18) (ha : a≤1) :
    15≤(l+a)%10+(l+1)%10 := by omega

private theorem last_shifted_false (r a : Nat) (hr : 15≤r) (hu : r≤18)
    (ha : a≤1) (value : 10=(14+(r+a)/10)%10+(r+1)%10) : False := by
  have carry : (r+a)/10=1 := by omega
  rw [carry] at value
  omega

private theorem last_base_false
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2)
    (p : Terminal55SevenEighthBoundary.ActualProfile 8 rows 160 m y v z u r s k x t l
      A B a b e alpha beta gamma delta epsilon zeta) (hs : s.val=9) : False := by
  have source := p.nine_source rfl hs
  have hl : 17≤l.val := by
    rcases source with ⟨hb,_,_,_,_,_,_⟩ | ⟨hb,_,_,_,_,_,_⟩ |
      ⟨_,_,_,_,_,hl,_⟩ <;> omega
  have edge57 := actual_edge 8 rows hc 217 (by decide)
  have edge58 := actual_edge 8 rows hc 218 (by decide)
  have ports57 := edge_ports 8 217 _ _ edge57
  have ports58 := edge_ports 8 218 _ _ edge58
  have h57six : 6<(rows.getD 217 []).length := by rw [ports57.1]; decide
  have h58six : 6<(rows.getD 218 []).length := by rw [ports58.1]; decide
  have h58seven : 7<(rows.getD 218 []).length := by rw [ports58.1]; decide
  have cut57 : highCarryAt (rows.getD 217 []) (scalarCarry 217) 7=1 :=
    physical_cut7 rows hc 217 (by decide)
  have cut58 : highCarryAt (rows.getD 218 []) (scalarCarry 218) 7=1 :=
    physical_cut7 rows hc 218 (by decide)
  have low57 := lowCarryAt_le_one (rows.getD 217 []) (leftLow 217 (cut 217)) 6
    ports57.2.2.1 (leftLow_le_one _ _)
  have value58 := nonmoving_cell 8 217 _ _ edge57 (by decide) (by decide) 6 (by decide)
  change (rows.getD 218 []).getD 6 0=
    lowDigitAt (rows.getD 217 []) (leftLow 217 (cut 217)) 6+
    highDigitAt (rows.getD 217 []) (scalarCarry 217) 6 at value58
  rw [lowDigitAt_eq _ _ 6 h57six,highDigitAt_eq _ _ 6 h57six,cut57] at value58
  have value58same : (rows.getD 218 []).getD 6 0=
      (l.val+lowCarryAt (rows.getD 217 []) (leftLow 217 (cut 217)) 6)%10+
      (l.val+1)%10 := by
    simpa only [p.prior.lval] using value58
  have lower58 : 15≤(rows.getD 218 []).getD 6 0 := by
    rw [value58same]
    exact large_seventh l.val _ hl (Nat.le_of_lt_succ l.isLt) low57
  have upper58 : (rows.getD 218 []).getD 6 0≤18 :=
    getD_bound _ ports58.2.2.1 6
  have low58 := lowCarryAt_le_one (rows.getD 218 []) (leftLow 218 (cut 218)) 6
    ports58.2.2.1 (leftLow_le_one _ _)
  have recurrence := lowCarryAt_succ (rows.getD 218 []) (leftLow 218 (cut 218)) 6 h58six
  have value59 := shifted_cell 8 218 _ _ edge58 (by decide) (by decide) 7 (by decide) (by decide)
  change (rows.getD 219 []).getD 7 0=
    lowDigitAt (rows.getD 218 []) (leftLow 218 (cut 218)) 7+
    highDigitAt (rows.getD 218 []) (scalarCarry 218) 6 at value59
  rw [lowDigitAt_eq _ _ 7 h58seven,highDigitAt_eq _ _ 6 h58six,
    cut58,recurrence,physical_eighth rows hc 218 (by decide),
    physical_eighth rows hc 219 (by decide)] at value59
  change 10=(14+((rows.getD 218 []).getD 6 0+
    lowCarryAt (rows.getD 218 []) (leftLow 218 (cut 218)) 6)/10)%10+
    ((rows.getD 218 []).getD 6 0+1)%10 at value59
  exact last_shifted_false _ _ lower58 upper58 low58 value59

/-- Every prior row and actual suffix remains in the returned profile. The
physical width8 fiber is now closed also at its last possible base160. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k x t l : Fin 19)
    (A B a b e alpha beta gamma delta epsilon zeta : Fin 2) : Prop where
  prior : Terminal55SevenEighthBoundary.ActualProfile
    width rows base m y v z u r s k x t l A B a b e alpha beta gamma delta epsilon zeta
  nine_width : s.val=9 → 9≤width

theorem caps_phase57_five_incoming_nine_width_nine_profile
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
    Terminal55SevenEighthBoundary.caps_phase57_five_incoming_eighth_boundary_profile
      width rows hc base hb hfive hfourth
  have nine_width : s.val=9 → 9≤width := by
    intro hs
    have lower := p.prior.prior.width_eight
    have not_eight : width≠8 := by
      intro hw
      have selected := p.nine_base hw hs
      have hc8 : capsB 8 rows=true := by simpa only [hw] using hc
      have p160 : Terminal55SevenEighthBoundary.ActualProfile
          8 rows 160 m y v z u r s k x t l
          A B a b e alpha beta gamma delta epsilon zeta := by
        simpa only [hw,selected] using p
      exact last_base_false rows hc8 m y v z u r s k x t l
        A B a b e alpha beta gamma delta epsilon zeta p160 hs
    omega
  exact ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,{
    prior := p
    nine_width := nine_width }⟩

theorem caps_phase57_five_incoming_nine_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfourth : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9) : 9≤width := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,alpha,beta,gamma,delta,epsilon,zeta,p⟩ :=
    caps_phase57_five_incoming_nine_width_nine_profile width rows hc base hb hfive hfourth
  exact p.nine_width (p.prior.prior.prior.prior.prior.sval.trans hs)

#print axioms caps_phase57_five_incoming_nine_width_nine_profile
#print axioms caps_phase57_five_incoming_nine_width_nine
end W20ScalarT240.Terminal55SevenNineWidthNine
